module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo A. Carrasco, Diego Fuentes, Eduardo
   Moreno, "Approximation algorithm for resource-constrained project scheduling problems with
   net present value objective", arXiv:2209.02029, https://arxiv.org/abs/2209.02029. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02029.GeometricAggregation

/-!
# Cumulative Resource Tracking and Greedy Topological Algorithm 1 (`algSort`)

Formalization of cumulative resource accounting and Algorithm 1 in Section 4
of Carrasco, Fuentes, and Moreno (`main_arXiv.tex`,
`arXiv:2209.02029`, lines 276–299):

1. **Cumulative resource accounting**: `schedTerm`, `cumResourceAvail`, `truncateSchedule`,
   `cumResourceUsage`, `HasCumResourcesFor`, `maxCompletion`, `hasCumResourcesFor_iff_Icc`, and
   `isScheduleFeasible_of_cumResourceUsage_le`.
2. **Algorithm 1 (`algSort`)**: `algJobOrder`, `algEarliestStartTime`, `algStep`,
   `algStep_eq_update_of_spec`, `algStep_eq_update_of_earliest`, `algSort`, unconditional
   termination and extended-horizon feasibility (`algSort_spec`, `isScheduleFeasible_algSort_max`),
   `algSort_step_bound`, and `scheduleNPV_algSort_le_aggNPV`.

## Main declarations

- `Papers.arxiv_2209_02029.schedTerm`, `Papers.arxiv_2209_02029.cumResourceAvail`,
  `Papers.arxiv_2209_02029.truncateSchedule`, `Papers.arxiv_2209_02029.cumResourceUsage`,
  `Papers.arxiv_2209_02029.HasCumResourcesFor`, `Papers.arxiv_2209_02029.maxCompletion`,
  `Papers.arxiv_2209_02029.hasCumResourcesFor_iff_Icc`.
- `Papers.arxiv_2209_02029.algJobOrder`, `Papers.arxiv_2209_02029.algEarliestStartTime`,
  `Papers.arxiv_2209_02029.algStep`, `Papers.arxiv_2209_02029.algStep_eq_update_of_spec`,
  `Papers.arxiv_2209_02029.algStep_eq_update_of_earliest`, `Papers.arxiv_2209_02029.algSort`,
  `Papers.arxiv_2209_02029.algSort_spec`, `Papers.arxiv_2209_02029.algSort_step_bound`,
  `Papers.arxiv_2209_02029.isScheduleFeasible_algSort_of_le`,
  `Papers.arxiv_2209_02029.isScheduleFeasible_algSort_max`,
  `Papers.arxiv_2209_02029.scheduleNPV_algSort_le_aggNPV`.

## Source correspondence

- `main_arXiv.tex` (`arXiv:2209.02029`), Section 4
  (`\label{sec:algo}`, lines 276–299).

## Formalization Notes

- **Section 4, Algorithm 1 (`\label{alg:sort}`, lines 287–293)**: (i) Line 289 initializes
  `t \gets \max\{\lfloor \tau_{s-1} \rfloor + 1, C_k + p_j \ \forall k \in \mathcal{P}_j\}`,
  omitting `s = 0` (`I_0 = [1]`) and omitting `p_j`; (ii) Line 290 tests `[t - p_j, t]` (`p_j + 1`
  periods instead of `[t - p_j + 1, t]`) and ignores periods `u > t` where previously scheduled
  jobs finish. Repaired `algSort` includes `p_j`, uses `intervalFirstPeriod`, and tests cumulative
  feasibility across all `u \ge 1`. Counterexamples appear in `AlgorithmWitnesses.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2209_02029

open Finset Relation

/-! ### 1. Cumulative Resource Accounting -/

section CumResourcesBase
variable {J K : Type*}

/-- Resource consumption up to period `u` of job `j` with completion status `v : WithBot ℕ`
on resource `k`. -/
def schedTerm (inst : ProjectInstance J K) (j : J) (v : WithBot ℕ) (u : ℕ) (k : K) : ℝ :=
  WithBot.recBotCoe 0 (fun cj ↦
    inst.demand j k * ((Finset.Icc (cj + 1 - inst.procTime j) cj ∩ Finset.Icc 1 u).card : ℝ)) v

lemma schedTerm_def (inst : ProjectInstance J K) (j : J) (v : WithBot ℕ) (u : ℕ) (k : K) :
    schedTerm inst j v u k = WithBot.recBotCoe 0 (fun cj ↦ inst.demand j k *
      ((Finset.Icc (cj + 1 - inst.procTime j) cj ∩ Finset.Icc 1 u).card : ℝ)) v := rfl

@[simp] theorem schedTerm_bot (inst : ProjectInstance J K) (j : J) (u : ℕ) (k : K) :
    schedTerm inst j ⊥ u k = 0 := rfl

@[simp] theorem schedTerm_coe (inst : ProjectInstance J K) (j : J) (t u : ℕ) (k : K) :
    schedTerm inst j (↑t) u k =
      inst.demand j k * ((Finset.Icc (t + 1 - inst.procTime j) t ∩ Finset.Icc 1 u).card : ℝ) :=
  rfl

private lemma schedTerm_coe_eq_zero_of_lt (inst : ProjectInstance J K) (j : J) {t u : ℕ}
    (hu : u < t + 1 - inst.procTime j) (k : K) :
    schedTerm inst j (↑t) u k = 0 := by
  rw [schedTerm_coe]
  have hempty : Finset.Icc (t + 1 - inst.procTime j) t ∩ Finset.Icc 1 u = ∅ := by
    ext v; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]

private lemma schedTerm_coe_le (inst : ProjectInstance J K) (hq : HasNonnegDemand inst)
    (j : J) (t u : ℕ) (k : K) :
    schedTerm inst j (↑t) u k ≤ inst.demand j k * (inst.procTime j : ℝ) := by
  rw [schedTerm_coe]
  have hcard : (Finset.Icc (t + 1 - inst.procTime j) t ∩ Finset.Icc 1 u).card ≤
      inst.procTime j := (Finset.card_le_card Finset.inter_subset_left).trans
    (by rw [Nat.card_Icc]; omega)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (hq.demand_nonneg j k)

/-- Cumulative availability of resource `k` up to period `u`: `∑ v ∈ Icc 1 u, inst.avail v k`. -/
def cumResourceAvail (inst : ProjectInstance J K) (u : ℕ) (k : K) : ℝ :=
  ∑ v ∈ Finset.Icc 1 u, inst.avail v k

lemma cumResourceAvail_def (inst : ProjectInstance J K) (u : ℕ) (k : K) :
    cumResourceAvail inst u k = ∑ v ∈ Finset.Icc 1 u, inst.avail v k := rfl

theorem cumResourceAvail_mono {inst : ProjectInstance J K} (hR : HasNonnegAvail inst)
    {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) (k : K) :
    cumResourceAvail inst u₁ k ≤ cumResourceAvail inst u₂ k :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h)
    fun v _ _ ↦ hR.avail_nonneg v k

/-- Schedule induced by truncating `C` to horizon `T` (jobs finishing after `T` become `⊥`). -/
def truncateSchedule (T : ℕ) (C : J → WithBot ℕ) (j : J) : WithBot ℕ :=
  WithBot.recBotCoe ⊥ (fun t ↦ if t ≤ T then (↑t : WithBot ℕ) else ⊥) (C j)

lemma truncateSchedule_def (T : ℕ) (C : J → WithBot ℕ) (j : J) :
    truncateSchedule T C j =
      WithBot.recBotCoe ⊥ (fun t ↦ if t ≤ T then (↑t : WithBot ℕ) else ⊥) (C j) := rfl

theorem truncateSchedule_eq_self {T : ℕ} {C : J → WithBot ℕ}
    (hC : ∀ j : J, ∀ t : ℕ, C j = ↑t → t ≤ T) : truncateSchedule T C = C := by
  ext j; rw [truncateSchedule_def]
  cases hCj : C j with
  | bot => rfl
  | coe t => simp [hC j t hCj]; rfl

end CumResourcesBase

section CumResources
variable {J K : Type*} [Fintype J]

/-- Cumulative resource usage of schedule `C : J → WithBot ℕ` up to period `u` on resource `k`. -/
def cumResourceUsage (inst : ProjectInstance J K) (C : J → WithBot ℕ) (u : ℕ) (k : K) : ℝ :=
  ∑ j : J, schedTerm inst j (C j) u k

lemma cumResourceUsage_def (inst : ProjectInstance J K) (C : J → WithBot ℕ) (u : ℕ) (k : K) :
    cumResourceUsage inst C u k = ∑ j : J, schedTerm inst j (C j) u k := rfl

@[simp] theorem cumResourceUsage_bot (inst : ProjectInstance J K) (u : ℕ) (k : K) :
    cumResourceUsage inst (fun _ ↦ ⊥) u k = 0 := by simp [cumResourceUsage_def]

private lemma cumResourceUsage_update [DecidableEq J] (inst : ProjectInstance J K)
    (C : J → WithBot ℕ) (j : J) (v : WithBot ℕ) (u : ℕ) (k : K) :
    cumResourceUsage inst (Function.update C j v) u k =
      cumResourceUsage inst C u k - schedTerm inst j (C j) u k + schedTerm inst j v u k := by
  rw [cumResourceUsage_def, cumResourceUsage_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ schedTerm inst i (C i) u k) (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j, schedTerm inst i (Function.update C j v i) u k =
      ∑ i ∈ Finset.univ.erase j, schedTerm inst i (C i) u k :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [Function.update_self, hrest]; ring

/-- Assigning job `j` completion time `t` on top of `C` is cumulatively resource-feasible across
all periods `u ≥ 1` and all resources `k`. -/
def HasCumResourcesFor (inst : ProjectInstance J K) (C : J → WithBot ℕ) (j : J) (t : ℕ) : Prop :=
  ∀ u : ℕ, 1 ≤ u → ∀ k : K,
    cumResourceUsage inst C u k - schedTerm inst j (C j) u k + schedTerm inst j (↑t) u k ≤
      cumResourceAvail inst u k

lemma hasCumResourcesFor_def (inst : ProjectInstance J K) (C : J → WithBot ℕ) (j : J) (t : ℕ) :
    HasCumResourcesFor inst C j t = (∀ u : ℕ, 1 ≤ u → ∀ k : K,
      cumResourceUsage inst C u k - schedTerm inst j (C j) u k + schedTerm inst j (↑t) u k ≤
        cumResourceAvail inst u k) := rfl

@[simp, grind =] theorem hasCumResourcesFor_iff (inst : ProjectInstance J K)
    (C : J → WithBot ℕ) (j : J) (t : ℕ) :
    HasCumResourcesFor inst C j t ↔ ∀ u : ℕ, 1 ≤ u → ∀ k : K,
      cumResourceUsage inst C u k - schedTerm inst j (C j) u k + schedTerm inst j (↑t) u k ≤
        cumResourceAvail inst u k := .rfl

theorem hasCumResourcesFor_iff_update [DecidableEq J] (inst : ProjectInstance J K)
    (C : J → WithBot ℕ) (j : J) (t : ℕ) :
    HasCumResourcesFor inst C j t ↔ ∀ u : ℕ, 1 ≤ u → ∀ k : K,
      cumResourceUsage inst (Function.update C j (↑t)) u k ≤ cumResourceAvail inst u k := by
  simp only [hasCumResourcesFor_iff, cumResourceUsage_update]

/-- Maximum scheduled completion time in `C` (`0` when all jobs are `⊥`). -/
def maxCompletion (C : J → WithBot ℕ) : ℕ :=
  Finset.univ.sup fun i : J ↦ (C i).unbotD 0

lemma maxCompletion_def (C : J → WithBot ℕ) :
    maxCompletion C = Finset.univ.sup fun i : J ↦ (C i).unbotD 0 := rfl

theorem le_maxCompletion {C : J → WithBot ℕ} {i : J} {ci : ℕ} (h : C i = ↑ci) :
    ci ≤ maxCompletion C := by
  have hle := Finset.le_sup (f := fun x : J ↦ (C x).unbotD 0) (Finset.mem_univ i)
  simpa [h, maxCompletion_def] using hle

private lemma cumResourceUsage_eq_const_of_ge_max {inst : ProjectInstance J K} {C : J → WithBot ℕ}
    {u : ℕ} (hu : maxCompletion C ≤ u) (k : K) :
    cumResourceUsage inst C u k = cumResourceUsage inst C (maxCompletion C) k := by
  rw [cumResourceUsage_def, cumResourceUsage_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hCi : C i with
  | bot => rfl
  | coe ci =>
    have hci_le : ci ≤ maxCompletion C := le_maxCompletion hCi
    have hinter : Finset.Icc (ci + 1 - inst.procTime i) ci ∩ Finset.Icc 1 u =
        Finset.Icc (ci + 1 - inst.procTime i) ci ∩ Finset.Icc 1 (maxCompletion C) := by
      ext v; simp only [Finset.mem_inter, Finset.mem_Icc]; omega
    simp only [schedTerm_def, WithBot.recBotCoe_coe, hinter]

/-- Finite-window characterization of `HasCumResourcesFor`: when `C j = ⊥`, `HasNonnegAvail inst`,
and `1 ≤ t`, checking periods in `[1, max t (maxCompletion C)]` is equivalent to checking all
`u ≥ 1`. -/
theorem hasCumResourcesFor_iff_Icc {inst : ProjectInstance J K}
    (hR : HasNonnegAvail inst) {C : J → WithBot ℕ}
    {j : J} (hbot : C j = ⊥) {t : ℕ} (ht : 1 ≤ t) :
    HasCumResourcesFor inst C j t ↔
      ∀ u ∈ Finset.Icc 1 (max t (maxCompletion C)), ∀ k : K,
        cumResourceUsage inst C u k + schedTerm inst j (↑t) u k ≤ cumResourceAvail inst u k := by
  classical
  refine ⟨fun h u hu k ↦ ?_, fun h u hu1 k ↦ ?_⟩
  · have := h u (Finset.mem_Icc.mp hu).1 k
    rwa [hbot, schedTerm_bot, sub_zero] at this
  rw [hbot, schedTerm_bot, sub_zero]
  let M := max t (maxCompletion C)
  by_cases huM : u ≤ M
  · exact h u (Finset.mem_Icc.mpr ⟨hu1, huM⟩) k
  · have hM_lt : M < u := not_le.mp huM
    have hM_max : maxCompletion (Function.update C j (↑t)) ≤ M := by
      rw [maxCompletion_def]; refine Finset.sup_le fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; rw [Function.update_self]
        change t ≤ M; exact le_max_left t (maxCompletion C)
      · rw [Function.update_of_ne hij]
        cases hCi : C i with
        | bot => simp
        | coe ci =>
          change ci ≤ M
          exact (le_maxCompletion hCi).trans (le_max_right t (maxCompletion C))
    have hM_mem : M ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨ht.trans (le_max_left _ _), le_rfl⟩
    have hconst : cumResourceUsage inst (Function.update C j (↑t)) u k =
        cumResourceUsage inst (Function.update C j (↑t)) M k :=
      (cumResourceUsage_eq_const_of_ge_max (hM_max.trans hM_lt.le) k).trans
        (cumResourceUsage_eq_const_of_ge_max hM_max k).symm
    simp only [cumResourceUsage_update, hbot, schedTerm_bot, sub_zero] at hconst
    have hM := (h M hM_mem k).trans (cumResourceAvail_mono hR hM_lt.le k)
    linarith

/-- Build `IsScheduleFeasible` from schedule bounds, precedence inequalities, and
`cumResourceUsage ≤ cumResourceAvail`. -/
theorem isScheduleFeasible_of_cumResourceUsage_le {inst : ProjectInstance J K} {T : ℕ}
    {C : J → WithBot ℕ} (hb : ∀ j : J, ∀ t : ℕ, C j = ↑t → inst.procTime j ≤ t ∧ 1 ≤ t ∧ t ≤ T)
    (hp : ∀ j k : J, ∀ tj : ℕ, C j = ↑tj → inst.prec.Adj j k →
      ∃ tk : ℕ, C k = ↑tk ∧ tk + inst.procTime j ≤ tj)
    (hr : ∀ u : ℕ, 1 ≤ u → ∀ k : K, cumResourceUsage inst C u k ≤ cumResourceAvail inst u k) :
    IsScheduleFeasible inst T C := by
  refine ⟨hb, hp, fun t ht k ↦ (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)).trans
    (hr t (Finset.mem_Icc.mp ht).1 k)⟩
  cases C j <;> simp [schedTerm_def]

end CumResources

/-! ### 2. Repaired Algorithm 1 (`\label{alg:sort}`, lines 280–299) -/

section AlgorithmOne
variable {J K : Type*}

/-- Flat `(job, interval)` execution sequence of Algorithm 1: iterates over `s ∈ 0 .. T_I` in
increasing order, and within each interval `s` selects jobs `j` in topological order `σ` with
`X j s = 1`. -/
noncomputable def algJobOrder (T_I : ℕ) (X : J → ℕ → ℝ) (σ : List J) : List (J × ℕ) :=
  let _ := Classical.propDecidable
  (List.range (T_I + 1)).flatMap fun s ↦ (σ.filter fun j ↦ decide (X j s = 1)).map fun j ↦ (j, s)

lemma algJobOrder_def (T_I : ℕ) (X : J → ℕ → ℝ) (σ : List J) : algJobOrder T_I X σ =
    let _ := Classical.propDecidable
    (List.range (T_I + 1)).flatMap fun s ↦
      (σ.filter fun j ↦ decide (X j s = 1)).map fun j ↦ (j, s) := rfl

theorem mem_algJobOrder_iff {T_I : ℕ} {X : J → ℕ → ℝ} {σ : List J} {j : J} {s : ℕ} :
    (j, s) ∈ algJobOrder T_I X σ ↔ j ∈ σ ∧ s ≤ T_I ∧ X j s = 1 := by
  classical
  rw [algJobOrder_def]
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  refine ⟨?_, fun ⟨hjσ, hs, hX⟩ ↦ ⟨s, Nat.lt_succ_of_le hs, j, ⟨hjσ, hX⟩, rfl, rfl⟩⟩
  rintro ⟨s', hs', j', ⟨hjσ, hX⟩, rfl, rfl⟩; exact ⟨hjσ, Nat.lt_succ_iff.mp hs', hX⟩

private lemma unique_one_of_Icc_sum_le_one {T : ℕ} {f : ℕ → ℝ}
    (hbin : ∀ t : ℕ, Optimization.IsBinary (f t)) (hsum : ∑ t ∈ Finset.Icc 0 T, f t ≤ 1)
    {t₁ t₂ : ℕ} (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) (hf₁ : f t₁ = 1) (hf₂ : f t₂ = 1) : t₁ = t₂ := by
  by_contra hne
  have hsub : ({t₁, t₂} : Finset ℕ) ⊆ Finset.Icc 0 T := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, ht₁⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_singleton.mp hu') ▸ ht₂⟩
  have hsum2 : (2 : ℝ) ≤ ∑ t ∈ Finset.Icc 0 T, f t := by
    calc (2 : ℝ) = f t₁ + f t₂ := by rw [hf₁, hf₂]; norm_num
      _ = ∑ t ∈ ({t₁, t₂} : Finset ℕ), f t := (Finset.sum_pair hne).symm
      _ ≤ ∑ t ∈ Finset.Icc 0 T, f t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ (hbin u).nonneg
  linarith

private lemma pairwise_idxOf_of_nodup [DecidableEq J] {l : List J} (hl : l.Nodup) :
    l.Pairwise (fun x y ↦ l.idxOf x < l.idxOf y) := by
  suffices h : l.Pairwise (fun x y ↦ x ∈ l ∧ y ∈ l ∧ l.idxOf x < l.idxOf y) from
    h.imp fun hxy ↦ hxy.2.2
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl; rw [List.pairwise_cons]
    refine ⟨fun b hb ↦ ⟨List.mem_cons_self, List.mem_cons_of_mem a hb, ?_⟩,
      (ih hl.2).imp fun {x y} ⟨hx, hy, hxy⟩ ↦
        ⟨List.mem_cons_of_mem a hx, List.mem_cons_of_mem a hy, ?_⟩⟩
    · rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (by rintro rfl; exact hl.1 hb)]
      exact Nat.succ_pos _
    · rw [List.idxOf_cons_ne _ (by rintro rfl; exact hl.1 hx),
        List.idxOf_cons_ne _ (by rintro rfl; exact hl.1 hy)]
      exact Nat.succ_lt_succ hxy

private lemma algJobOrder_pairwise [DecidableEq J] (T_I : ℕ) (X : J → ℕ → ℝ) {σ : List J}
    (hσ : σ.Nodup) : (algJobOrder T_I X σ).Pairwise
      (fun p q ↦ p.2 < q.2 ∨ (p.2 = q.2 ∧ σ.idxOf p.1 < σ.idxOf q.1)) := by
  classical
  rw [algJobOrder_def, List.pairwise_flatMap]; refine ⟨fun u _ ↦ ?_, ?_⟩
  · rw [List.pairwise_map]
    exact ((pairwise_idxOf_of_nodup hσ).sublist List.filter_sublist).imp fun {x y} h ↦
      .inr ⟨rfl, h⟩
  · rw [List.pairwise_iff_getElem]; intro i₁ i₂ hi₁ hi₂ hi x hx y hy
    simp only [List.length_range] at hi₁ hi₂
    simp only [List.getElem_range, List.mem_map, List.mem_filter] at hx hy
    obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy; exact .inl hi

private lemma algJobOrder_nodup_fst {T_I : ℕ} {X : J → ℕ → ℝ} {σ : List J} (hσ : σ.Nodup)
    (hbin : ∀ j : J, ∀ s : ℕ, Optimization.IsBinary (X j s))
    (honce : ∀ j : J, ∑ s ∈ Finset.Icc 0 T_I, X j s ≤ 1) :
    ((algJobOrder T_I X σ).map Prod.fst).Nodup := by
  classical
  rw [algJobOrder_def, List.map_flatMap]
  have hmap : ((List.range (T_I + 1)).flatMap fun s ↦
      ((σ.filter fun j ↦ decide (X j s = 1)).map fun j ↦ (j, s)).map Prod.fst) =
      (List.range (T_I + 1)).flatMap fun s ↦ σ.filter fun j ↦ decide (X j s = 1) :=
    List.flatMap_congr fun s _ ↦ by simp [Function.comp_def]
  rw [hmap, List.nodup_flatMap]; refine ⟨fun s _ ↦ hσ.filter _, ?_⟩
  rw [List.pairwise_iff_getElem]; intro a b ha hb hab j hj1 hj2
  simp only [List.length_range] at ha hb
  simp only [List.getElem_range, List.mem_filter, decide_eq_true_eq] at hj1 hj2
  have hba := unique_one_of_Icc_sum_le_one (hbin j) (honce j) (Nat.lt_succ_iff.mp ha)
    (Nat.lt_succ_iff.mp hb) hj1.2 hj2.2
  omega

private lemma aggPrec_of_isAggFeasible {J K : Type*} [Fintype J] {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε : ℝ} (hε : 0 < ε) {X : J → ℕ → ℝ}
    (hX : IsAggFeasible inst hacyc ε X) {j k : J} (hjk : inst.prec.Adj j k) {s : ℕ}
    (hs : s ≤ aggHorizon ε inst.horizon) (hXjs : X j s = 1) :
    ∃ sk : ℕ, sk ≤ s ∧ X k sk = 1 := by
  have hs_mem : s ∈ Finset.Icc 0 (aggHorizon ε inst.horizon) :=
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, hs⟩
  have h1 : (1 : ℝ) ≤
      aggPrecBound ε s (longestPathDuration inst.prec hacyc inst.procTime j k) (X k) :=
    (le_of_eq hXjs.symm).trans ((Finset.single_le_sum (fun u _ ↦ hX.nonneg j u)
      (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩)).trans (hX.prec_le (.single hjk) hs_mem))
  have hge1 : 1 ≤ tau ε s - (longestPathDuration inst.prec hacyc inst.procTime j k : ℝ) := by
    by_contra hlt; rw [aggPrecBound_of_lt_one (not_le.mp hlt)] at h1; norm_num at h1
  rw [aggPrecBound_of_one_le hge1] at h1
  obtain ⟨sk, hsk_mem, hsk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by linarith : ∑ u ∈ Finset.Icc 0 (intervalIdx ε (tau ε s -
      (longestPathDuration inst.prec hacyc inst.procTime j k : ℝ))), X k u ≠ 0)
  have hΔ_nn : (0 : ℝ) ≤ (longestPathDuration inst.prec hacyc inst.procTime j k : ℝ) :=
    Nat.cast_nonneg _
  have hsk_le_s : sk ≤ s := (Finset.mem_Icc.mp hsk_mem).2.trans
    ((intervalIdx_mono hε (by linarith)).trans_eq (intervalIdx_tau hε s))
  exact ⟨sk, hsk_le_s, (hX.binary k sk).eq_one_of_ne_zero hsk_ne⟩

private lemma algJobOrder_prefix_closed {J K : Type*} [Fintype J] [DecidableEq J]
    {inst : ProjectInstance J K} {hacyc : inst.prec.IsAcyclic} {ε : ℝ} (hε : 0 < ε)
    {X : J → ℕ → ℝ} (hX : IsAggFeasible inst hacyc ε X) {σ : List J}
    (hσ : IsTopologicalOrder inst.prec Finset.univ σ)
    {pref suf : List (J × ℕ)} {j : J} {s : ℕ}
    (heq : algJobOrder (aggHorizon ε inst.horizon) X σ = pref ++ (j, s) :: suf) :
    (∀ p ∈ pref, p.2 ≤ s) ∧
      ∀ k : J, inst.prec.Adj j k → ∃ sk : ℕ, (k, sk) ∈ pref ∧ sk ≤ s := by
  let T_I := aggHorizon ε inst.horizon
  have hjs_mem : (j, s) ∈ algJobOrder T_I X σ := heq ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨-, hs_le, hXjs⟩ := mem_algJobOrder_iff.mp hjs_mem
  have hpair := algJobOrder_pairwise T_I X hσ.1
  rw [heq, List.pairwise_append, List.pairwise_cons] at hpair
  refine ⟨fun p hp ↦ ?_, fun k hjk ↦ ?_⟩
  · rcases hpair.2.2 p hp (j, s) List.mem_cons_self with hlt | ⟨heq2, _⟩ <;>
      [exact hlt.le; exact heq2.le]
  · obtain ⟨sk, hsk_le, hXk⟩ := aggPrec_of_isAggFeasible hε hX hjk hs_le hXjs
    have hk_mem : (k, sk) ∈ algJobOrder T_I X σ :=
      mem_algJobOrder_iff.mpr ⟨(hσ.2.1 k).mpr (Finset.mem_univ k), hsk_le.trans hs_le, hXk⟩
    rw [heq, List.mem_append, List.mem_cons] at hk_mem
    rcases hk_mem with hk_pref | hk_eq | hk_suf
    · exact ⟨sk, hk_pref, hsk_le⟩
    · exfalso; obtain rfl := (Prod.mk.inj hk_eq).1; exact hacyc.ne_of_transGen (.single hjk) rfl
    · exfalso
      have hidx_lt : σ.idxOf k < σ.idxOf j := hσ.2.2 (Finset.mem_univ j) (Finset.mem_univ k) hjk
      rcases hpair.2.1.1 (k, sk) hk_suf with hlt' | ⟨-, hlt'⟩ <;> dsimp only at hlt' <;> omega

section AlgSortDefs
variable {J K : Type*} [Fintype J]

/-- Repaired greedy earliest candidate completion time for Algorithm 1 (line 289):
`max (max (intervalFirstPeriod ε s) (inst.procTime j)) (sup_{k ∈ P_j} (C_k + p_j))`. -/
noncomputable def algEarliestStartTime (inst : ProjectInstance J K) (ε : ℝ)
    (C : J → WithBot ℕ) (j : J) (s : ℕ) : ℕ :=
  let _ := Classical.propDecidable
  max (max (intervalFirstPeriod ε s) (inst.procTime j))
    (Finset.univ.sup fun k : J ↦
      if inst.prec.Adj j k then match C k with | ⊥ => 0 | (ck : ℕ) => ck + inst.procTime j
      else 0)

lemma algEarliestStartTime_def (inst : ProjectInstance J K) (ε : ℝ) (C : J → WithBot ℕ)
    (j : J) (s : ℕ) : algEarliestStartTime inst ε C j s = let _ := Classical.propDecidable
      max (max (intervalFirstPeriod ε s) (inst.procTime j)) (Finset.univ.sup fun k : J ↦
        if inst.prec.Adj j k then match C k with | ⊥ => 0 | (ck : ℕ) => ck + inst.procTime j
        else 0) := rfl

theorem intervalFirstPeriod_le_algEarliestStartTime (inst : ProjectInstance J K) (ε : ℝ)
    (C : J → WithBot ℕ) (j : J) (s : ℕ) :
    intervalFirstPeriod ε s ≤ algEarliestStartTime inst ε C j s :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem procTime_le_algEarliestStartTime (inst : ProjectInstance J K) (ε : ℝ)
    (C : J → WithBot ℕ) (j : J) (s : ℕ) :
    inst.procTime j ≤ algEarliestStartTime inst ε C j s :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem prec_add_le_algEarliestStartTime (inst : ProjectInstance J K) (ε : ℝ)
    (C : J → WithBot ℕ) {j k : J} (hjk : inst.prec.Adj j k) {ck : ℕ} (hCk : C k = ↑ck) (s : ℕ) :
    ck + inst.procTime j ≤ algEarliestStartTime inst ε C j s := by
  classical
  have hsup := Finset.le_sup (f := fun k' : J ↦
    if inst.prec.Adj j k' then match C k' with | ⊥ => 0 | (ck' : ℕ) => ck' + inst.procTime j
    else 0) (Finset.mem_univ k)
  simp only [hjk, ↓reduceIte, hCk] at hsup; exact hsup.trans (le_max_right _ _)

/-- Single greedy step of Algorithm 1 for `(j, s)`: assigns `j` the smallest
`t ≥ algEarliestStartTime` satisfying cumulative resource feasibility across all periods and
resources. -/
noncomputable def algStep (inst : ProjectInstance J K) (ε : ℝ) (C : J → WithBot ℕ)
    (j : J) (s : ℕ) : J → WithBot ℕ :=
  let _ := Classical.propDecidable
  let _ := Classical.decEq J
  let t0 := algEarliestStartTime inst ε C j s
  if h : ∃ t : ℕ, t0 ≤ t ∧ HasCumResourcesFor inst C j t then Function.update C j (↑(Nat.find h))
  else C

lemma algStep_def (inst : ProjectInstance J K) (ε : ℝ) (C : J → WithBot ℕ) (j : J) (s : ℕ) :
    algStep inst ε C j s = let _ := Classical.propDecidable; let _ := Classical.decEq J
      let t0 := algEarliestStartTime inst ε C j s
      if h : ∃ t : ℕ, t0 ≤ t ∧ HasCumResourcesFor inst C j t then
        Function.update C j (↑(Nat.find h)) else C := rfl

/-- Repaired Algorithm 1: sequentially assigns each job `j` scheduled by `X`
in interval-then-topological order `algJobOrder` to the earliest cumulatively feasible period. -/
noncomputable def algSort (inst : ProjectInstance J K) (ε : ℝ) (X : J → ℕ → ℝ) (σ : List J) :
    J → WithBot ℕ :=
  (algJobOrder (aggHorizon ε inst.horizon) X σ).foldl
    (fun C p ↦ algStep inst ε C p.1 p.2) (fun _ ↦ ⊥)

lemma algSort_def (inst : ProjectInstance J K) (ε : ℝ) (X : J → ℕ → ℝ) (σ : List J) :
    algSort inst ε X σ = (algJobOrder (aggHorizon ε inst.horizon) X σ).foldl
      (fun C p ↦ algStep inst ε C p.1 p.2) (fun _ ↦ ⊥) := rfl

end AlgSortDefs

section AlgSortCorrectness
variable {J K : Type*} [Fintype J]

private lemma intervalFirstPeriod_le_ceil_tau {ε : ℝ} (hε : 0 < ε) (s : ℕ) :
    intervalFirstPeriod ε s ≤ Nat.ceil (tau ε s) := by
  rcases s with _ | s
  · rw [intervalFirstPeriod_zero, tau_zero, Nat.ceil_one]
  · rw [intervalFirstPeriod_succ]
    exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr
      ((Nat.floor_le (tau_pos hε s).le).trans_lt ((tau_lt_tau_iff hε).mpr s.lt_succ_self)))

private lemma aggResourceTerm_nonneg {ε : ℝ} (hε : 0 < ε) {q : ℝ} (hq : 0 ≤ q)
    (p s : ℕ) {v : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hv : v ∈ Finset.Icc 0 (intervalIdx ε (tau ε s + p) - 1)) :
    0 ≤ q * ((p : ℝ) - max 0 (tau ε v - tau ε s)) * x := by
  refine mul_nonneg (mul_nonneg hq ?_) hx
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · rw [Nat.cast_zero, add_zero, intervalIdx_tau hε s] at hv
    have hv_le : v ≤ s := (Finset.mem_Icc.mp hv).2.trans (Nat.sub_le s 1)
    rw [max_eq_left (sub_nonpos.mpr ((tau_le_tau_iff hε).mpr hv_le)), sub_zero, Nat.cast_zero]
  · have hpos : 0 < intervalIdx ε (tau ε s + p) := (lt_intervalIdx_iff_tau_lt hε).mpr
      (by rw [tau_zero]; linarith [one_le_tau hε.le s, (Nat.one_le_cast.mpr hp_pos : (1 : ℝ) ≤ p)])
    have hv_lt : tau ε v < tau ε s + p :=
      (lt_intervalIdx_iff_tau_lt hε).mp (by have := (Finset.mem_Icc.mp hv).2; omega)
    linarith [max_le (Nat.cast_nonneg p) (by linarith : tau ε v - tau ε s ≤ (p : ℝ))]

private lemma exists_hasCumResourcesFor_step {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε : ℝ} (hε : 0 < ε) (hq : HasNonnegDemand inst)
    (hR : HasNonnegAvail inst) {X : J → ℕ → ℝ} (hX : IsAggFeasible inst hacyc ε X)
    {C : J → WithBot ℕ} (hC_cum : ∀ u : ℕ, 1 ≤ u → ∀ k : K,
      cumResourceUsage inst C u k ≤ cumResourceAvail inst u k)
    {j : J} (hbot : C j = ⊥) {s : ℕ} (hs : s ≤ aggHorizon ε inst.horizon) (hXjs : X j s = 1)
    (hC_supp : ∀ i : J, C i ≠ ⊥ → ∃ si ≤ s, X i si = 1) :
    let t0 := algEarliestStartTime inst ε C j s
    let tHi := max t0 (max (Nat.ceil (tau ε s) - 1) (maxCompletion C) + inst.procTime j)
    HasCumResourcesFor inst C j (if inst.procTime j = 0 then t0 else tHi) := by
  classical
  dsimp only
  split_ifs with hp0
  · intro u hu1 k; rw [hbot, schedTerm_bot, sub_zero, schedTerm_coe]
    have hempty : Finset.Icc (algEarliestStartTime inst ε C j s + 1 - inst.procTime j)
        (algEarliestStartTime inst ε C j s) ∩ Finset.Icc 1 u = ∅ := by
      ext v; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]; exact hC_cum u hu1 k
  · have hp_pos : 0 < inst.procTime j := Nat.pos_of_ne_zero hp0
    let t0 := algEarliestStartTime inst ε C j s
    let tHi := max t0 (max (Nat.ceil (tau ε s) - 1) (maxCompletion C) + inst.procTime j)
    intro u hu1 k; rw [hbot, schedTerm_bot, sub_zero]
    by_cases hlt : u < tHi + 1 - inst.procTime j
    · rw [schedTerm_coe_eq_zero_of_lt inst j hlt k, add_zero]; exact hC_cum u hu1 k
    · have hceil_pos : 1 ≤ Nat.ceil (tau ε s) :=
        Nat.succ_le_of_lt (Nat.ceil_pos.mpr (tau_pos hε s))
      have hu_ge_ceil : Nat.ceil (tau ε s) ≤ u := by omega
      have hres := hX.resources_le (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hs⟩) k
      have husage_le : cumResourceUsage inst C u k + schedTerm inst j (↑tHi) u k ≤
          ∑ i : J, if C i ≠ ⊥ ∨ i = j then inst.demand i k * (inst.procTime i : ℝ) else 0 := by
        rw [cumResourceUsage_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
          hbot, schedTerm_bot, zero_add, add_comm, ← Finset.add_sum_erase Finset.univ
            (fun i ↦ if C i ≠ ⊥ ∨ i = j then inst.demand i k * (inst.procTime i : ℝ) else 0)
            (Finset.mem_univ j)]
        refine add_le_add
          (by simp only [or_true, ↓reduceIte]; exact schedTerm_coe_le inst hq j tHi u k)
          (Finset.sum_le_sum fun i hi ↦ ?_)
        cases hCi : C i with
        | bot => simp [(Finset.mem_erase.mp hi).1]
        | coe ci =>
          simp only [ne_eq, WithBot.coe_ne_bot, not_false_eq_true, true_or, ↓reduceIte]
          exact schedTerm_coe_le inst hq i ci u k
      have hagg_ge : ∑ i : J, (if C i ≠ ⊥ ∨ i = j then
            inst.demand i k * (inst.procTime i : ℝ) else 0) ≤
          ∑ i : J, ∑ v ∈ Finset.Icc 0 (intervalIdx ε (tau ε s + inst.procTime i) - 1),
            inst.demand i k * ((inst.procTime i : ℝ) - max 0 (tau ε v - tau ε s)) * X i v := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hterm_nn : ∀ v ∈ Finset.Icc 0 (intervalIdx ε (tau ε s + inst.procTime i) - 1),
            0 ≤ inst.demand i k * ((inst.procTime i : ℝ) - max 0 (tau ε v - tau ε s)) * X i v :=
          fun v hv ↦ aggResourceTerm_nonneg hε (hq.demand_nonneg i k) (inst.procTime i) s
            (hX.nonneg i v) hv
        split_ifs with hi
        · rcases Nat.eq_zero_or_pos (inst.procTime i) with hpi0 | hpi_pos
          · have hnn := Finset.sum_nonneg hterm_nn
            simp only [hpi0, Nat.cast_zero] at hnn
            rw [hpi0, Nat.cast_zero, mul_zero]; exact hnn
          · obtain ⟨si, hsi_le, hXisi⟩ :=
              hi.elim (hC_supp i) fun heq ↦ ⟨s, le_rfl, heq ▸ hXjs⟩
            have hlt_idx : s < intervalIdx ε (tau ε s + inst.procTime i) :=
              (lt_intervalIdx_iff_tau_lt hε).mpr
                (by linarith [(Nat.one_le_cast.mpr hpi_pos : (1 : ℝ) ≤ inst.procTime i)])
            have hsi_bnd : si ∈ Finset.Icc 0 (intervalIdx ε (tau ε s + inst.procTime i) - 1) :=
              Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
            have hterm_eq : inst.demand i k * (inst.procTime i : ℝ) =
                inst.demand i k * ((inst.procTime i : ℝ) -
                  max 0 (tau ε si - tau ε s)) * X i si := by
              rw [max_eq_left (sub_nonpos.mpr ((tau_le_tau_iff hε).mpr hsi_le)), sub_zero,
                hXisi, mul_one]
            exact hterm_eq ▸ Finset.single_le_sum hterm_nn hsi_bnd
        · exact Finset.sum_nonneg hterm_nn
      exact husage_le.trans (hagg_ge.trans (hres.trans (by
        rw [← cumResourceAvail_def]; exact cumResourceAvail_mono hR hu_ge_ceil k)))

/-- Exact update characterization for `algStep` when `t` is the smallest period
`≥ algEarliestStartTime inst ε C j s` satisfying `HasCumResourcesFor inst C j t`. -/
theorem algStep_eq_update_of_spec [DecidableEq J] {inst : ProjectInstance J K}
    {ε : ℝ} {C : J → WithBot ℕ} {j : J} {s t : ℕ}
    (ht_ge : algEarliestStartTime inst ε C j s ≤ t)
    (ht_res : HasCumResourcesFor inst C j t)
    (ht_min : ∀ t' : ℕ, algEarliestStartTime inst ε C j s ≤ t' → t' < t →
      ¬ HasCumResourcesFor inst C j t') :
    algStep inst ε C j s = Function.update C j (↑t) := by
  classical
  rw [algStep_def]; dsimp only
  split_ifs with h
  · ext x; dsimp only [Function.update]; split_ifs with h1
    · subst h1; refine congrArg ((↑) : ℕ → WithBot ℕ) (le_antisymm
        (@Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) h _ ⟨ht_ge, ht_res⟩) ?_)
      exact not_lt.mp fun hlt ↦ ht_min _
        (@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) h).1 hlt
        (@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) h).2
    · rfl
  · exact absurd ⟨t, ht_ge, ht_res⟩ h

/-- Exact update characterization for `algStep` when `t0 = algEarliestStartTime inst ε C j s`
already satisfies `HasCumResourcesFor inst C j t0`. -/
theorem algStep_eq_update_of_earliest [DecidableEq J] {inst : ProjectInstance J K}
    {ε : ℝ} {C : J → WithBot ℕ} {j : J} {s t0 : ℕ}
    (hest : algEarliestStartTime inst ε C j s = t0) (hres : HasCumResourcesFor inst C j t0) :
    algStep inst ε C j s = Function.update C j (↑t0) :=
  algStep_eq_update_of_spec hest.le hres fun _ ht' hlt _ ↦ by omega

private structure PartialAlgInv (inst : ProjectInstance J K) (ε : ℝ)
    (pref : List (J × ℕ)) (C : J → WithBot ℕ) : Prop where
  dom : ∀ j : J, C j ≠ ⊥ ↔ j ∈ pref.map Prod.fst
  bounds : ∀ j : J, ∀ t : ℕ, C j = ↑t → inst.procTime j ≤ t ∧ 1 ≤ t
  interval_lb : ∀ j : J, ∀ s : ℕ, (j, s) ∈ pref →
    ∃ t : ℕ, C j = ↑t ∧ intervalFirstPeriod ε s ≤ t ∧ intervalStart ε s ≤ (t : ℝ)
  prec : ∀ j k : J, ∀ tj : ℕ, C j = ↑tj → inst.prec.Adj j k →
    ∃ tk : ℕ, C k = ↑tk ∧ tk + inst.procTime j ≤ tj
  cum : ∀ u : ℕ, 1 ≤ u → ∀ k : K, cumResourceUsage inst C u k ≤ cumResourceAvail inst u k

private lemma partialAlgInv_nil (inst : ProjectInstance J K) (ε : ℝ) (hR : HasNonnegAvail inst) :
    PartialAlgInv inst ε [] (fun _ ↦ ⊥) where
  dom j := by simp
  bounds _ _ h := absurd h WithBot.bot_ne_coe
  interval_lb _ _ h := by simp at h
  prec _ _ _ h _ := absurd h WithBot.bot_ne_coe
  cum u _ k := by
    rw [cumResourceUsage_bot, cumResourceAvail_def]
    exact Finset.sum_nonneg fun v _ ↦ hR.avail_nonneg v k

private lemma partialAlgInv_step [DecidableEq J] {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε : ℝ} (hε : 0 < ε) (hq : HasNonnegDemand inst)
    (hR : HasNonnegAvail inst) {X : J → ℕ → ℝ} (hX : IsAggFeasible inst hacyc ε X)
    {σ : List J} (hσ : IsTopologicalOrder inst.prec Finset.univ σ)
    {pref suf : List (J × ℕ)} {j : J} {s : ℕ}
    (heq : algJobOrder (aggHorizon ε inst.horizon) X σ = pref ++ (j, s) :: suf)
    {C : J → WithBot ℕ} (hinv : PartialAlgInv inst ε pref C) :
    let C' := algStep inst ε C j s
    let t0 := algEarliestStartTime inst ε C j s
    PartialAlgInv inst ε (pref ++ [(j, s)]) C' ∧
      (∃ t : ℕ, C' j = ↑t ∧ t0 ≤ t ∧
        t ≤ max t0 (max (Nat.ceil (tau ε s) - 1) (maxCompletion C) + inst.procTime j) ∧
        (∀ t' : ℕ, t0 ≤ t' → t' < t → ¬ HasCumResourcesFor inst C j t')) := by
  classical
  have hnodup : ((algJobOrder (aggHorizon ε inst.horizon) X σ).map Prod.fst).Nodup :=
    algJobOrder_nodup_fst hσ.1 hX.binary hX.sum_le_one
  have hj_not : j ∉ pref.map Prod.fst := by
    rw [heq, List.map_append, List.map_cons, List.nodup_append] at hnodup
    exact fun hmem ↦ hnodup.2.2 j hmem j List.mem_cons_self rfl
  have hC_bot : C j = ⊥ := not_ne_iff.mp fun hne ↦ hj_not ((hinv.dom j).mp hne)
  obtain ⟨-, hs_le, hXjs⟩ := mem_algJobOrder_iff.mp
    (heq ▸ List.mem_append_right _ List.mem_cons_self)
  obtain ⟨hpref_le, hpref_prec⟩ := algJobOrder_prefix_closed hε hX hσ heq
  have hC_supp : ∀ i : J, C i ≠ ⊥ → ∃ si ≤ s, X i si = 1 := fun i hi ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((hinv.dom i).mp hi)
    exact ⟨p.2, hpref_le p hp, (mem_algJobOrder_iff.mp (heq ▸ List.mem_append_left _ hp)).2.2⟩
  have hwit := exists_hasCumResourcesFor_step hε hq hR hX hinv.cum hC_bot hs_le hXjs hC_supp
  set t0 := algEarliestStartTime inst ε C j s
  set tHi := max t0 (max (Nat.ceil (tau ε s) - 1) (maxCompletion C) + inst.procTime j)
  have hcand_ge : t0 ≤ if inst.procTime j = 0 then t0 else tHi := by
    split_ifs <;> [exact le_rfl; exact le_max_left _ _]
  have hex : ∃ t : ℕ, t0 ≤ t ∧ HasCumResourcesFor inst C j t := ⟨_, hcand_ge, hwit⟩
  set t := Nat.find hex
  have ht_spec : t0 ≤ t ∧ HasCumResourcesFor inst C j t := Nat.find_spec hex
  have hmin : ∀ t' : ℕ, t0 ≤ t' → t' < t → ¬ HasCumResourcesFor inst C j t' :=
    fun t' ht0 hlt hres ↦ Nat.find_min hex hlt ⟨ht0, hres⟩
  have hC'_eq : algStep inst ε C j s = Function.update C j (↑t) :=
    algStep_eq_update_of_spec ht_spec.1 ht_spec.2 hmin
  have ht_le_tHi : t ≤ tHi := (Nat.find_min' hex ⟨hcand_ge, hwit⟩).trans
    (by split_ifs <;> [exact le_max_left _ _; exact le_rfl])
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, t, ?_, ht_spec.1, ht_le_tHi, hmin⟩
  · intro i
    rw [hC'_eq, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
    by_cases hij : i = j
    · subst hij; simp [Function.update_self]
    · rw [Function.update_of_ne hij, hinv.dom i]; simp [hij]
  · intro i u hCi; rw [hC'_eq] at hCi
    by_cases hij : i = j
    · subst hij; rw [Function.update_self] at hCi; obtain rfl := WithBot.coe_inj.mp hCi
      exact ⟨(procTime_le_algEarliestStartTime inst ε C i s).trans ht_spec.1,
        (one_le_intervalFirstPeriod ε s).trans
          ((intervalFirstPeriod_le_algEarliestStartTime inst ε C i s).trans ht_spec.1)⟩
    · rw [Function.update_of_ne hij] at hCi; exact hinv.bounds i u hCi
  · intro i si hi; rw [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi_pref | hi_eq
    · have hij : i ≠ j := fun heq_ij ↦ hj_not (List.mem_map.mpr ⟨(i, si), hi_pref, heq_ij⟩)
      obtain ⟨ti, hCi, hfp, hst⟩ := hinv.interval_lb i si hi_pref
      exact ⟨ti, by rw [hC'_eq, Function.update_of_ne hij, hCi], hfp, hst⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi_eq
      have hfp : intervalFirstPeriod ε si ≤ t :=
        (intervalFirstPeriod_le_algEarliestStartTime inst ε C i si).trans ht_spec.1
      refine ⟨t, by rw [hC'_eq, Function.update_self], hfp,
        (intervalStart_le_intervalFirstPeriod ε si).trans (Nat.cast_le.mpr hfp)⟩
  · intro a b ta hCa hab; rw [hC'_eq] at hCa
    by_cases haj : a = j
    · subst haj; rw [Function.update_self] at hCa; obtain rfl := WithBot.coe_inj.mp hCa
      obtain ⟨sb, hb_pref, -⟩ := hpref_prec b hab
      obtain ⟨tb, hCb, -, -⟩ := hinv.interval_lb b sb hb_pref
      have hbj : b ≠ a := fun heq_ba ↦ hj_not (List.mem_map.mpr ⟨(b, sb), hb_pref, heq_ba⟩)
      exact ⟨tb, by rw [hC'_eq, Function.update_of_ne hbj, hCb],
        (prec_add_le_algEarliestStartTime inst ε C hab hCb s).trans ht_spec.1⟩
    · rw [Function.update_of_ne haj] at hCa
      obtain ⟨tb, hCb, hle⟩ := hinv.prec a b ta hCa hab
      have hbj : b ≠ j := fun heq_bj ↦ absurd hCb ((heq_bj ▸ hC_bot) ▸ WithBot.bot_ne_coe)
      exact ⟨tb, by rw [hC'_eq, Function.update_of_ne hbj, hCb], hle⟩
  · intro u hu k; rw [hC'_eq]; exact (hasCumResourcesFor_iff_update inst C j t).mp ht_spec.2 u hu k
  · rw [hC'_eq, Function.update_self]

private lemma foldl_algStep_inv [DecidableEq J] {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε : ℝ} (hε : 0 < ε) (hq : HasNonnegDemand inst)
    (hR : HasNonnegAvail inst) {X : J → ℕ → ℝ} (hX : IsAggFeasible inst hacyc ε X)
    {σ : List J} (hσ : IsTopologicalOrder inst.prec Finset.univ σ)
    (pref suf : List (J × ℕ)) (heq : algJobOrder (aggHorizon ε inst.horizon) X σ = pref ++ suf) :
    PartialAlgInv inst ε pref
      (pref.foldl (fun C p ↦ algStep inst ε C p.1 p.2) (fun _ ↦ ⊥)) := by
  induction pref using List.reverseRecOn generalizing suf with
  | nil => simpa using partialAlgInv_nil inst ε hR
  | append_singleton pref' p ih =>
    rcases p with ⟨j, s⟩; rw [List.append_assoc, List.singleton_append] at heq
    have hinv' := ih ((j, s) :: suf) heq
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (partialAlgInv_step hε hq hR hX hσ heq hinv').1

private lemma foldl_algStep_eq_of_notMem (inst : ProjectInstance J K) (ε : ℝ)
    (L : List (J × ℕ)) (C : J → WithBot ℕ) {j : J} (hj : j ∉ L.map Prod.fst) :
    (L.foldl (fun C' p ↦ algStep inst ε C' p.1 p.2) C) j = C j := by
  classical
  induction L generalizing C with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨a, sa⟩; rw [List.map_cons, List.mem_cons, not_or] at hj; dsimp only at hj
    rw [List.foldl_cons, ih _ hj.2, algStep_def]; dsimp only
    split_ifs <;> [exact Function.update_of_ne hj.1 _ C; rfl]

/-- Complete specification of `algSort`: exact scheduled support matching `X`, positive bounds
`p_j ≤ C_j` and `1 ≤ C_j`, interval start bounds `intervalFirstPeriod ε s ≤ C_j` and
`intervalStart ε s ≤ C_j`, precedence feasibility, and global cumulative resource feasibility. -/
theorem algSort_spec [DecidableEq J] {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε : ℝ} (hε : 0 < ε) (hq : HasNonnegDemand inst)
    (hR : HasNonnegAvail inst) {X : J → ℕ → ℝ} (hX : IsAggFeasible inst hacyc ε X)
    {σ : List J} (hσ : IsTopologicalOrder inst.prec Finset.univ σ) :
    let C := algSort inst ε X σ
    (∀ j : J, C j ≠ ⊥ ↔ ∃ s ∈ Finset.Icc 0 (aggHorizon ε inst.horizon), X j s = 1) ∧
    (∀ j : J, ∀ t : ℕ, C j = ↑t → inst.procTime j ≤ t ∧ 1 ≤ t) ∧
    (∀ j : J, ∀ s ∈ Finset.Icc 0 (aggHorizon ε inst.horizon), X j s = 1 →
      ∃ t : ℕ, C j = ↑t ∧ intervalFirstPeriod ε s ≤ t ∧ intervalStart ε s ≤ (t : ℝ)) ∧
    (∀ j k : J, ∀ tj : ℕ, C j = ↑tj → inst.prec.Adj j k →
      ∃ tk : ℕ, C k = ↑tk ∧ tk + inst.procTime j ≤ tj) ∧
    (∀ u : ℕ, 1 ≤ u → ∀ k : K, cumResourceUsage inst C u k ≤ cumResourceAvail inst u k) := by
  have hinv := foldl_algStep_inv hε hq hR hX hσ (algJobOrder (aggHorizon ε inst.horizon) X σ) []
    (List.append_nil _).symm
  rw [← algSort_def] at hinv
  refine ⟨fun j ↦ ?_, hinv.bounds, fun j s hs hXjs ↦ ?_, hinv.prec, hinv.cum⟩
  · rw [hinv.dom j, List.mem_map]; constructor
    · rintro ⟨⟨a, s⟩, ha, rfl⟩; obtain ⟨-, hs, hXa⟩ := mem_algJobOrder_iff.mp ha
      exact ⟨s, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hs⟩, hXa⟩
    · rintro ⟨s, hs, hXjs⟩
      exact ⟨(j, s), mem_algJobOrder_iff.mpr ⟨(hσ.2.1 j).mpr (Finset.mem_univ j),
        (Finset.mem_Icc.mp hs).2, hXjs⟩, rfl⟩
  · exact hinv.interval_lb j s (mem_algJobOrder_iff.mpr
      ⟨(hσ.2.1 j).mpr (Finset.mem_univ j), (Finset.mem_Icc.mp hs).2, hXjs⟩)

/-- Step-level deterministic completion-time upper bound and greedy minimality for `algSort`:
at `(j, s)` in `algJobOrder = pref ++ (j, s) :: suf`, `C j = ↑t` satisfies
`t ≤ max (algEarliestStartTime ...) (max (Nat.ceil (tau ε s) - 1) (maxCompletion C_pref) + p_j)`
and no `t' ∈ [algEarliestStartTime ..., t)` has cumulative resources. -/
theorem algSort_step_bound [DecidableEq J] {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε : ℝ} (hε : 0 < ε) (hq : HasNonnegDemand inst)
    (hR : HasNonnegAvail inst) {X : J → ℕ → ℝ} (hX : IsAggFeasible inst hacyc ε X)
    {σ : List J} (hσ : IsTopologicalOrder inst.prec Finset.univ σ)
    {pref suf : List (J × ℕ)} {j : J} {s : ℕ}
    (heq : algJobOrder (aggHorizon ε inst.horizon) X σ = pref ++ (j, s) :: suf) :
    let C_pref := pref.foldl (fun C p ↦ algStep inst ε C p.1 p.2) (fun _ ↦ ⊥)
    let t0 := algEarliestStartTime inst ε C_pref j s
    ∃ t : ℕ, algSort inst ε X σ j = ↑t ∧ t0 ≤ t ∧
      t ≤ max t0 (max (Nat.ceil (tau ε s) - 1) (maxCompletion C_pref) + inst.procTime j) ∧
      (0 < inst.procTime j →
        t ≤ max (Nat.ceil (tau ε s) - 1) (maxCompletion C_pref) + inst.procTime j) ∧
      (∀ t' : ℕ, t0 ≤ t' → t' < t → ¬ HasCumResourcesFor inst C_pref j t') := by
  dsimp only
  have hinv := foldl_algStep_inv hε hq hR hX hσ pref ((j, s) :: suf) heq
  obtain ⟨-, t, ht_eq, ht0, ht_le, hmin⟩ := partialAlgInv_step hε hq hR hX hσ heq hinv
  have hnodup := algJobOrder_nodup_fst hσ.1 hX.binary hX.sum_le_one
  have hj_not_suf : j ∉ suf.map Prod.fst := by
    rw [heq, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnodup
    exact hnodup.2.1.1
  set C_pref := pref.foldl (fun C p ↦ algStep inst ε C p.1 p.2) (fun _ ↦ ⊥)
  have hfinal : algSort inst ε X σ j = (algStep inst ε C_pref j s) j := by
    rw [algSort_def, heq, List.foldl_append, List.foldl_cons]
    exact foldl_algStep_eq_of_notMem inst ε suf _ hj_not_suf
  refine ⟨t, hfinal.trans ht_eq, ht0, ht_le, fun hp ↦ ?_, hmin⟩
  have hceil_le : intervalFirstPeriod ε s ≤
      max (Nat.ceil (tau ε s) - 1) (maxCompletion C_pref) + inst.procTime j := by
    have hceil_pos : 1 ≤ Nat.ceil (tau ε s) := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (tau_pos hε s))
    have hfp := intervalFirstPeriod_le_ceil_tau hε s
    have hm := le_max_left (Nat.ceil (tau ε s) - 1) (maxCompletion C_pref)
    omega
  have hprec_le : algEarliestStartTime inst ε C_pref j s ≤
      max (Nat.ceil (tau ε s) - 1) (maxCompletion C_pref) + inst.procTime j := by
    classical
    rw [algEarliestStartTime_def]
    refine max_le (max_le hceil_le (Nat.le_add_left _ _)) (Finset.sup_le fun k _ ↦ ?_)
    split_ifs with hjk
    · cases hCk : C_pref k with
      | bot => exact Nat.zero_le _
      | coe ck => exact Nat.add_le_add_right ((le_maxCompletion hCk).trans (le_max_right _ _)) _
    · exact Nat.zero_le _
  exact ht_le.trans (max_le hprec_le le_rfl)

/-- `algSort` yields an `IsScheduleFeasible` schedule over any horizon `T'` bounding all its
completion times. -/
theorem isScheduleFeasible_algSort_of_le [DecidableEq J] {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε : ℝ} (hε : 0 < ε) (hq : HasNonnegDemand inst)
    (hR : HasNonnegAvail inst) {X : J → ℕ → ℝ} (hX : IsAggFeasible inst hacyc ε X)
    {σ : List J} (hσ : IsTopologicalOrder inst.prec Finset.univ σ) {T' : ℕ}
    (hT' : ∀ j : J, ∀ t : ℕ, algSort inst ε X σ j = ↑t → t ≤ T') :
    IsScheduleFeasible inst T' (algSort inst ε X σ) :=
  have hs := algSort_spec hε hq hR hX hσ
  isScheduleFeasible_of_cumResourceUsage_le
    (fun j t hj ↦ ⟨(hs.2.1 j t hj).1, (hs.2.1 j t hj).2, hT' j t hj⟩) hs.2.2.2.1 hs.2.2.2.2

/-- Unconditional extended-horizon schedule feasibility of `algSort`. -/
theorem isScheduleFeasible_algSort_max [DecidableEq J] {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε : ℝ} (hε : 0 < ε) (hq : HasNonnegDemand inst)
    (hR : HasNonnegAvail inst) {X : J → ℕ → ℝ} (hX : IsAggFeasible inst hacyc ε X)
    {σ : List J} (hσ : IsTopologicalOrder inst.prec Finset.univ σ) :
    IsScheduleFeasible inst (max inst.horizon (maxCompletion (algSort inst ε X σ)))
      (algSort inst ε X σ) :=
  isScheduleFeasible_algSort_of_le hε hq hR hX hσ fun _ _ hj ↦
    (le_maxCompletion hj).trans (le_max_right _ _)

/-- **Upper bound on Algorithm 1 objective**: when `f_j ≥ 0`, `r ≥ 0`, and `ε > 0`,
`scheduleNPV inst (algSort inst ε X σ) ≤ aggNPV inst ε X` (line 299 and line 326). -/
theorem scheduleNPV_algSort_le_aggNPV [DecidableEq J] {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε : ℝ} (hε : 0 < ε) (hq : HasNonnegDemand inst)
    (hR : HasNonnegAvail inst) (hr : 0 ≤ inst.discountRate)
    (hf : ∀ j : J, 0 ≤ inst.revenue j) {X : J → ℕ → ℝ} (hX : IsAggFeasible inst hacyc ε X)
    {σ : List J} (hσ : IsTopologicalOrder inst.prec Finset.univ σ) :
    scheduleNPV inst (algSort inst ε X σ) ≤ aggNPV inst ε X := by
  have hs := algSort_spec hε hq hR hX hσ
  rw [scheduleNPV_def, aggNPV_def]; set C := algSort inst ε X σ
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases eq_or_lt_of_le (hf j) with hf0 | hf_pos
  · rw [← hf0]; cases C j <;> simp
  · simp only [hf_pos, ↓reduceIte]
    by_cases hex : ∃ s ∈ Finset.Icc 0 (aggHorizon ε inst.horizon), X j s = 1
    · obtain ⟨s, hs_mem, hXjs⟩ := hex
      obtain ⟨t, hCt, -, hstart⟩ := hs.2.2.1 j s hs_mem hXjs
      rw [hCt]; dsimp only
      have hterm : inst.revenue j / (1 + inst.discountRate) ^ t ≤
          (inst.revenue j / (1 + inst.discountRate) ^ intervalStart ε s) * X j s := by
        rw [hXjs, mul_one, ← Real.rpow_natCast]
        exact div_le_div_of_nonneg_left hf_pos.le (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hstart)
      exact hterm.trans (Finset.single_le_sum (fun u _ ↦ mul_nonneg
        (div_nonneg hf_pos.le (Real.rpow_pos_of_pos (by linarith) _).le) (hX.nonneg j u)) hs_mem)
    · have hCj_bot : C j = ⊥ := not_ne_iff.mp fun hne ↦ hex ((hs.1 j).mp hne)
      rw [hCj_bot]; dsimp only
      exact Finset.sum_nonneg fun u _ ↦
        mul_nonneg (div_nonneg hf_pos.le (Real.rpow_pos_of_pos (by linarith) _).le) (hX.nonneg j u)

end AlgSortCorrectness
end AlgorithmOne

end Papers.arxiv_2209_02029
