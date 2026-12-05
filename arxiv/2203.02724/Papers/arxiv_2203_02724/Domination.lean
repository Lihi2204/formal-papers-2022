module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuto Mitsunobu, Reiji Suda, Vorapong
   Suppakitpaisarn, "Worst-Case Analysis of LPT Scheduling on Small Number of Non-Identical
   Processors", arXiv:2203.02724, https://arxiv.org/abs/2203.02724. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02724.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimality, Domination, and Structural Lemmas

This module formalizes the core structural properties of minimal instances from
Mitsunobu–Suda–Suppakitpaisarn (`arXiv:2203.02724`):

* Lemma `sec21` (Section 2.2): `(w'_I(p) + 1) / s(p) ≥ ρ_I` for every processor `p`.
* Principle of Domination (Section 2.2): no processor dominates any processor in a minimal
  instance (proved unconditionally via a cycle-free orbit-exit construction handling all
  overlaps between `T*_I(q)` and `T'_I(p)`).
* Lemma `sec31` (Section 3): no processor is empty in an optimal schedule of a minimal
  instance, and no `T'_I(p)` is empty unless `ρ_I = 1`.
* Lemma `sec32` (Section 3): `|T*_I(1)| ≥ 2` when `I` is minimal and `m ≥ 2`.
* Lemma `lem15` (Section 5): `n ≤ ∑_i t(i) ≤ (m - 1) / (ρ_I - 1)` for minimal `I`.
-/

public section

namespace Papers.arxiv_2203_02724

section Helpers

variable {m n : ℕ}

/-- In a normalized instance, `t(i) ≥ 1` for every task `i`. -/
theorem one_le_size_of_normalized {I : Instance m n} (hnorm : IsNormalized I) (i : Fin n) :
    1 ≤ I.size i := by
  obtain ⟨_, hn, _, _, hsize, hlast⟩ := (isNormalized_iff I).mp hnorm
  have hle : i ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    change i.val ≤ n - 1
    have := i.isLt
    omega
  rw [← hlast]
  exact hsize hle

/-- In a normalized instance, `approxRatio I = lptMakespan I`. -/
theorem approxRatio_eq_lptMakespan_of_normalized {I : Instance m n} (hnorm : IsNormalized I) :
    approxRatio I = lptMakespan I := by
  obtain ⟨_, _, hopt, _, _, _⟩ := (isNormalized_iff I).mp hnorm
  rw [approxRatio_eq_div, hopt, div_one]

/-- In a normalized instance with optimal schedule `A_opt`, `w*_I(p) ≤ s(p)` for every `p`. -/
theorem workload_le_speed_of_optimal {I : Instance m n} {A_opt : Fin n → Fin m}
    (hnorm : IsNormalized I) (hoptA : IsOptimal I A_opt) (p : Fin m) :
    workload I A_opt p ≤ I.speed p := by
  obtain ⟨_, _, hopt, _, _, _⟩ := (isNormalized_iff I).mp hnorm
  have h := workload_le_makespan_mul_speed I A_opt p
  rw [(isOptimal_iff I A_opt).mp hoptA, hopt, one_mul] at h
  exact h

private theorem sum_filter_castSucc_dom {k : ℕ} (P : Fin (k + 1) → Prop) [DecidablePred P]
    (f : Fin (k + 1) → ℝ) (hlast : ¬ P (Fin.last k)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ P i.castSucc), f i.castSucc =
      ∑ j ∈ Finset.univ.filter P, f j := by
  refine Finset.sum_bij (fun i _ ↦ i.castSucc) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro a _ b _ h; exact Fin.castSucc_injective k h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hne : j ≠ Fin.last k := fun h ↦ hlast (h ▸ hj)
    refine ⟨j.castPred hne, ?_, Fin.castSucc_castPred j hne⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_castPred]
    exact hj
  · intro i _; rfl

end Helpers

section LemmaSec21

variable {m n : ℕ}

/-- **Lemma 2** (, Section 2.2 of `arXiv:2203.02724`):
If `I` is minimal (and normalized) with ordered worst-case LPT schedule `A`, then
`ρ_I ≤ (w'_I(p) + 1) / s(p)` for every processor `p`. -/
theorem lemma_sec21 {I : Instance m n} {A : Fin n → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (p : Fin m) :
    approxRatio I ≤ (workloadWithoutLast I A p + 1) / I.speed p := by
  obtain ⟨hm, hn, hopt, _, _, hlast⟩ := (isNormalized_iff I).mp hnorm
  obtain ⟨hsize_anti, hlpt_min⟩ := (isLPTOrdered_iff I A).mp hord
  rw [approxRatio_eq_lptMakespan_of_normalized hnorm]
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hlpt_step : (workloadWithoutLast I A (A last) + 1) / I.speed (A last) ≤
      (workloadWithoutLast I A p + 1) / I.speed p := by
    have h := hlpt_min last p
    rw [prefixWorkload_refl_last I A hn, prefixWorkload_refl_last I A hn, hlast] at h
    exact h
  refine le_trans ?_ hlpt_step
  -- Case split on `n = 1` vs `n ≥ 2`.
  rcases Nat.eq_or_lt_of_le hn with hn1 | hn2
  · -- When `n = 1`, `A last` is the only task, so `makespan I A = completionTime I A (A last)`.
    have hlast0 : ∀ i : Fin n, i = last := fun i ↦ by
      ext; change i.val = n - 1; have := i.isLt; omega
    have hm1 : makespan I A = (workloadWithoutLast I A (A last) + 1) / I.speed (A last) := by
      apply le_antisymm
      · rw [makespan_le_iff hm]
        intro q
        by_cases hq : q = A last
        · subst hq
          rw [completionTime_eq_div, workload_eq_workloadWithoutLast_add I A hn (A last)]
          simp [last, hlast]
        · have hempty : taskSet A q = ∅ := by
            ext i
            simp only [mem_taskSet, Finset.notMem_empty, iff_false]
            rw [hlast0 i]
            exact Ne.symm hq
          have hzero : completionTime I A q = 0 := by
            rw [completionTime_eq_div, workload_eq_zero_of_empty I A hempty, zero_div]
          rw [hzero]
          exact div_nonneg (by linarith [workloadWithoutLast_nonneg I A (A last)])
            (I.speed_pos (A last)).le
      · have hct : completionTime I A (A last) =
            (workloadWithoutLast I A (A last) + 1) / I.speed (A last) := by
          rw [completionTime_eq_div, workload_eq_workloadWithoutLast_add I A hn (A last)]
          simp [last, hlast]
        rw [← hct]
        exact completionTime_le_makespan I A (A last)
    rw [← hmax, hm1]
  · -- When `n = k + 1` with `0 < k`, delete task `last` to form `J : Instance m k`.
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk : 0 < k := by omega
    let J : Instance m k :=
      { speed := I.speed
        size := fun i ↦ I.size i.castSucc
        speed_pos := I.speed_pos
        size_nonneg := fun i ↦ I.size_nonneg i.castSucc }
    let A_J : Fin k → Fin m := fun i ↦ A i.castSucc
    have hwork_J : ∀ q : Fin m, workload J A_J q = workloadWithoutLast I A q := by
      intro q
      have hset : lptWithoutLast A q =
          Finset.univ.filter (fun j : Fin (k + 1) ↦ A j = q ∧ j.val + 1 < k + 1) := by
        ext j; simp [mem_lptWithoutLast]
      have hsetJ : taskSet A_J q = Finset.univ.filter (fun i : Fin k ↦ A_J i = q) := by
        ext i; simp [mem_taskSet]
      rw [workload_eq_sum, workloadWithoutLast_eq_sum, hset, hsetJ,
        ← sum_filter_castSucc_dom
          (fun j : Fin (k + 1) ↦ A j = q ∧ j.val + 1 < k + 1) I.size
          (fun h ↦ by simp [Fin.val_last] at h)]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A_J, Fin.val_castSucc]
      exact ⟨fun h ↦ ⟨h, by omega⟩, fun h ↦ h.1⟩
    have hAJ_lpt : IsLPTOrdered J A_J := by
      rw [isLPTOrdered_iff]
      refine ⟨fun a b hab ↦ hsize_anti (Fin.castSucc_le_castSucc_iff.mpr hab), fun i q ↦ ?_⟩
      have hpw : ∀ r : Fin m,
          prefixWorkload J A_J (Equiv.refl _) i r =
            prefixWorkload I A (Equiv.refl _) i.castSucc r := by
        intro r
        rw [prefixWorkload_refl, prefixWorkload_refl]
        rw [← sum_filter_castSucc_dom (fun b : Fin (k + 1) ↦ b < i.castSucc ∧ A b = r) I.size
          (fun h ↦ not_lt.mpr (Fin.le_last _) h.1)]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext a
        simp [A_J, Fin.castSucc_lt_castSucc_iff]
      simp only [hpw]
      exact hlpt_min i.castSucc q
    have hoptJ_pos : 0 < optMakespan J :=
      optMakespan_pos_of_size_pos J hm (i := ⟨0, hk⟩)
        (by linarith [one_le_size_of_normalized hnorm (⟨0, hk⟩ : Fin k).castSucc])
    have hoptJ_le : optMakespan J ≤ 1 := by
      obtain ⟨B, hB⟩ := exists_optAssignment I hm
      let B_J : Fin k → Fin m := fun i ↦ B i.castSucc
      have hle' : makespan J B_J ≤ makespan I B := by
        rw [makespan_le_iff hm]
        intro q
        refine le_trans ?_ (completionTime_le_makespan I B q)
        rw [completionTime_eq_div, completionTime_eq_div, workload_eq_sum, workload_eq_sum]
        refine div_le_div_of_nonneg_right ?_ (I.speed_pos q).le
        have htsJ : taskSet B_J q = Finset.univ.filter (fun i : Fin k ↦ B_J i = q) := by
          ext i; simp [mem_taskSet]
        rw [htsJ]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ B_J i = q), J.size i =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ B j = q ∧ j.val + 1 < k + 1),
              I.size j := by
          rw [← sum_filter_castSucc_dom
            (fun j : Fin (k + 1) ↦ B j = q ∧ j.val + 1 < k + 1) I.size
            (fun h ↦ by simp [Fin.val_last] at h)]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, B_J, Fin.val_castSucc]
          exact ⟨fun h ↦ ⟨h, by omega⟩, fun h ↦ h.1⟩
        rw [h1]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ I.size_nonneg i)
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact mem_taskSet.mpr hj.1
      rw [← hopt, ← (isOptimal_iff I B).mp hB]
      exact le_trans (optMakespan_le J B_J) hle'
    have hratioJ_lt : approxRatio J < lptMakespan I := by
      have hlt := ((isMinimal_iff I).mp hmin).2.2.2 m k le_rfl (Nat.le_succ k) (by simp) J
        hm hk hoptJ_pos
      rwa [approxRatio_eq_lptMakespan_of_normalized hnorm] at hlt
    have hmkJ_lt : makespan J A_J < makespan I A := by
      have h1 : makespan J A_J ≤ lptMakespan J :=
        makespan_le_lptMakespan hAJ_lpt.toIsLPTSchedule
      have h2 : lptMakespan J = approxRatio J * optMakespan J := by
        rw [approxRatio_eq_div]
        exact (div_mul_cancel₀ _ hoptJ_pos.ne').symm
      have h3 : approxRatio J * optMakespan J ≤ approxRatio J :=
        mul_le_of_le_one_right (le_trans (by norm_num) (one_le_approxRatio J hm hoptJ_pos))
          hoptJ_le
      linarith [hmax]
    -- Therefore the processor attaining `makespan I A` must be `A last`.
    obtain ⟨q, hq⟩ := exists_completionTime_eq_makespan I A hm
    have hlast_k : (⟨k + 1 - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin (k + 1)) = last := rfl
    have hq_eq : q = A last := by
      by_contra hne
      have hct : completionTime I A q = completionTime J A_J q := by
        rw [completionTime_eq_div, completionTime_eq_div,
          workload_eq_workloadWithoutLast_add I A hn q, hwork_J q, hlast_k]
        simp only [Ne.symm hne, ↓reduceIte, add_zero]
        rfl
      have hle := completionTime_le_makespan J A_J q
      linarith
    subst hq_eq
    rw [← hmax, ← hq, completionTime_eq_div, workload_eq_workloadWithoutLast_add I A hn (A last),
      hlast_k]
    simp only [↓reduceIte]
    have hlast_eq : I.size last = 1 := hlast
    rw [hlast_eq]

end LemmaSec21

section PrincipleOfDomination

variable {m n : ℕ}

/-- Orbit-exit construction for domination: given finite sets `Q, P` and a map `f` from `Q` into
`P` satisfying `∑_{f(j) = i} t(j) ≤ t(i)` for all `i ∈ P` with strictly positive weights `t > 0`,
there exists a map `g` from `Q \ P` into `P \ Q` satisfying `∑_{g(j) = y} t(j) ≤ t(y)` for every
`y ∈ P \ Q`. -/
private theorem exists_disjoint_domination_map {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, 0 < t i)
    (Q P : Finset (Fin n)) (f : Fin n → Fin n)
    (hf_mem : ∀ j ∈ Q, f j ∈ P)
    (hf_le : ∀ i ∈ P, ∑ j ∈ Q.filter (fun j ↦ f j = i), t j ≤ t i) :
    ∃ g : Fin n → Fin n,
      (∀ j ∈ Q \ P, g j ∈ P \ Q) ∧
      (∀ y ∈ P \ Q, ∑ j ∈ (Q \ P).filter (fun j ↦ g j = y), t j ≤ t y) := by
  classical
  let S : Finset (Fin n) := Q ∩ P
  -- Predicate: `x ∈ Q` exits `S` in `k ≥ 1` steps of `f`.
  let exitsAt : Fin n → ℕ → Prop := fun x k ↦
    1 ≤ k ∧ f^[k] x ∈ P \ Q ∧ ∀ r, 1 ≤ r → r < k → f^[r] x ∈ S
  let exits : Fin n → Prop := fun x ↦ ∃ k, exitsAt x k
  -- Step 1: Every `j ∈ Q \ P` eventually exits `S`.
  have hexits_diff : ∀ j ∈ Q \ P, exits j := by
    intro j hj
    have hjQ : j ∈ Q := (Finset.mem_sdiff.mp hj).1
    have hjnotP : j ∉ P := (Finset.mem_sdiff.mp hj).2
    -- First show `∃ k ≥ 1, f^[k] j ∉ S`.
    have hnot_all : ∃ k : ℕ, 1 ≤ k ∧ f^[k] j ∉ S := by
      by_contra hall
      push Not at hall
      -- Every iterate `f^[r] j` for `r ≥ 1` lies in `S`.
      let seq : Fin (S.card + 1) → Fin n := fun r ↦ f^[r.val + 1] j
      have hmaps : ∀ r : Fin (S.card + 1), seq r ∈ S := fun r ↦ hall (r.val + 1) (by omega)
      -- By pigeonhole, `seq` is not injective.
      have hnot_inj : ¬ Function.Injective seq := by
        intro hinj
        have hle : (Finset.univ : Finset (Fin (S.card + 1))).card ≤ S.card :=
          Finset.card_le_card_of_injOn seq (fun r _ ↦ hmaps r) (fun a _ b _ h ↦ hinj h)
        simp at hle
      simp only [Function.Injective, not_forall] at hnot_inj
      obtain ⟨r₁, r₂, hseq_eq, hr_ne⟩ := hnot_inj
      -- Ensure `a < b` with `1 ≤ a` and `f^[a] j = f^[b] j`.
      have hab : ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ f^[a] j = f^[b] j := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr_ne) with hlt | hgt
        · exact ⟨r₁.val + 1, r₂.val + 1, by omega, by omega, hseq_eq⟩
        · exact ⟨r₂.val + 1, r₁.val + 1, by omega, by omega, hseq_eq.symm⟩
      obtain ⟨a, b, ha1, hab_lt, hcyc_eq⟩ := hab
      -- Cycle `C = {f^[t] j | a ≤ t < b} ⊆ S`.
      let C : Finset (Fin n) := (Finset.Ico a b).image (fun r ↦ f^[r] j)
      have hC_sub_S : C ⊆ S := by
        intro x hx
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
        exact hall r (by have := (Finset.mem_Ico.mp hr).1; omega)
      have hC_sub_P : C ⊆ P := Finset.Subset.trans hC_sub_S Finset.inter_subset_right
      have hC_sub_Q : C ⊆ Q := Finset.Subset.trans hC_sub_S Finset.inter_subset_left
      have hf_C : ∀ x ∈ C, f x ∈ C := by
        intro x hx
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
        have hra := (Finset.mem_Ico.mp hr).1
        have hrb := (Finset.mem_Ico.mp hr).2
        have hstep : f (f^[r] j) = f^[r + 1] j := (Function.iterate_succ_apply' f r j).symm
        rw [hstep]
        by_cases hlast : r + 1 = b
        · rw [hlast, ← hcyc_eq]
          exact Finset.mem_image.mpr ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab_lt⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨r + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
      -- Pick the least `k` such that `f^[k] j ∈ C`; note `k ≥ 1` because `j ∉ P ⊇ C`.
      have hexC : ∃ k : ℕ, f^[k] j ∈ C :=
        ⟨a, Finset.mem_image.mpr ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab_lt⟩, rfl⟩⟩
      let k₀ := Nat.find hexC
      have hk₀_mem : f^[k₀] j ∈ C := Nat.find_spec hexC
      have hk₀_pos : 1 ≤ k₀ := by
        by_contra h0
        have hk0 : k₀ = 0 := by omega
        rw [hk0, Function.iterate_zero_apply] at hk₀_mem
        exact hjnotP (hC_sub_P hk₀_mem)
      let x₀ : Fin n := f^[k₀ - 1] j
      have hx₀_notC : x₀ ∉ C := Nat.find_min hexC (by omega : k₀ - 1 < k₀)
      have hx₀_Q : x₀ ∈ Q := by
        by_cases h1 : k₀ = 1
        · simp [x₀, h1, hjQ]
        · exact (Finset.mem_inter.mp (hall (k₀ - 1) (by omega))).1
      have hfx₀_C : f x₀ ∈ C := by
        have hstep : f (f^[k₀ - 1] j) = f^[k₀] j := by
          rw [← Function.iterate_succ_apply' f (k₀ - 1) j, Nat.succ_eq_add_one,
            Nat.sub_add_cancel hk₀_pos]
        rw [show f x₀ = f^[k₀] j from hstep]
        exact hk₀_mem
      -- Sum `hf_le` over `C` to derive `∑ C t ≥ ∑ C t + t x₀`, contradiction.
      have hsum_le : ∑ x ∈ Q.filter (fun x ↦ f x ∈ C), t x ≤ ∑ i ∈ C, t i := by
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := Q.filter (fun x ↦ f x ∈ C)) (t := C) (g := f) (f := t)
          (fun x hx ↦ (Finset.mem_filter.mp hx).2)
        rw [← hfib]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hfilt : (Q.filter (fun x ↦ f x ∈ C)).filter (fun x ↦ f x = i) =
            Q.filter (fun x ↦ f x = i) := by
          ext x
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨hxQ, _⟩, hfx⟩ ↦ ⟨hxQ, hfx⟩, fun ⟨hxQ, hfx⟩ ↦ ⟨⟨hxQ, hfx ▸ hi⟩, hfx⟩⟩
        rw [hfilt]
        exact hf_le i (hC_sub_P hi)
      have hsub : insert x₀ C ⊆ Q.filter (fun x ↦ f x ∈ C) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxC
        · exact Finset.mem_filter.mpr ⟨hx₀_Q, hfx₀_C⟩
        · exact Finset.mem_filter.mpr ⟨hC_sub_Q hxC, hf_C x hxC⟩
      have hge : t x₀ + ∑ i ∈ C, t i ≤ ∑ x ∈ Q.filter (fun x ↦ f x ∈ C), t x := by
        rw [← Finset.sum_insert hx₀_notC]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ ↦ (ht x).le)
      linarith [ht x₀]
    -- Take the least `k ≥ 1` with `f^[k] j ∉ S`.
    let k := Nat.find hnot_all
    have hk_spec := Nat.find_spec hnot_all
    have hk_min : ∀ r, 1 ≤ r → r < k → f^[r] j ∈ S := by
      intro r hr1 hrk
      have hnot := Nat.find_min hnot_all hrk
      push Not at hnot
      exact hnot hr1
    have hprev_Q : f^[k - 1] j ∈ Q := by
      by_cases h1 : k = 1
      · simp [h1, hjQ]
      · exact (Finset.mem_inter.mp (hk_min (k - 1) (by omega) (by omega))).1
    have hfk_P : f^[k] j ∈ P := by
      have hstep : f^[k] j = f (f^[k - 1] j) := by
        rw [← Function.iterate_succ_apply' f (k - 1) j, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hk_spec.1]
      rw [hstep]
      exact hf_mem _ hprev_Q
    have hfk_notQ : f^[k] j ∉ Q := fun hQ ↦ hk_spec.2 (Finset.mem_inter.mpr ⟨hQ, hfk_P⟩)
    exact ⟨k, hk_spec.1, Finset.mem_sdiff.mpr ⟨hfk_P, hfk_notQ⟩, hk_min⟩
  -- Step 2: Define `exitTime` and `g` on all `x` satisfying `exits x`.
  let g : Fin n → Fin n := fun x ↦ if h : exits x then f^[Nat.find h] x else x
  -- Key step property: if `exits x` and `g x = y`, then either `f x = y`, or
  -- `f x ∈ S ∧ exits (f x) ∧ g (f x) = y`.
  have hstep_g : ∀ x y : Fin n, (hx : exits x) → g x = y →
      f x = y ∨ (f x ∈ S ∧ exits (f x) ∧ g (f x) = y) := by
    intro x y hx hgx
    have hspec := Nat.find_spec hx
    have hgx' : f^[Nat.find hx] x = y := by simpa [g, hx] using hgx
    rcases eq_or_lt_of_le hspec.1 with hk1 | hk2
    · left
      rw [← hgx', ← hk1, Function.iterate_one]
    · right
      have hfxS : f x ∈ S := by
        have h := hspec.2.2 1 le_rfl hk2
        simpa [Function.iterate_one] using h
      have hiter_sub : f^[Nat.find hx - 1] (f x) = f^[Nat.find hx] x := by
        rw [← Function.iterate_succ_apply f (Nat.find hx - 1) x, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hspec.1]
      have hex_fx : exits (f x) := by
        refine ⟨Nat.find hx - 1, by omega, ?_, ?_⟩
        · rw [hiter_sub]
          exact hspec.2.1
        · intro r hr1 hrlt
          have hiter : f^[r] (f x) = f^[r + 1] x := (Function.iterate_succ_apply f r x).symm
          rw [hiter]
          exact hspec.2.2 (r + 1) (by omega) (by omega)
      -- Uniqueness of the first exit time implies `Nat.find hex_fx = Nat.find hx - 1`.
      have hfind_eq : Nat.find hex_fx = Nat.find hx - 1 := by
        have hfx_spec := Nat.find_spec hex_fx
        apply le_antisymm
        · exact Nat.find_min' hex_fx ⟨by omega, by rw [hiter_sub]; exact hspec.2.1,
            fun r hr1 hrlt ↦ by
              have hiter : f^[r] (f x) = f^[r + 1] x := (Function.iterate_succ_apply f r x).symm
              rw [hiter]; exact hspec.2.2 (r + 1) (by omega) (by omega)⟩
        · by_contra hlt
          push Not at hlt
          have hmemS := hspec.2.2 (Nat.find hex_fx + 1) (by omega) (by omega)
          have hiter : f^[Nat.find hex_fx + 1] x = f^[Nat.find hex_fx] (f x) :=
            Function.iterate_succ_apply f (Nat.find hex_fx) x
          rw [hiter] at hmemS
          exact (Finset.mem_sdiff.mp hfx_spec.2.1).2 (Finset.mem_inter.mp hmemS).1
      refine ⟨hfxS, hex_fx, ?_⟩
      simp only [g, hex_fx, ↓reduceDIte, hfind_eq, hiter_sub, hgx']
  -- Step 3: Verify `g` maps `Q \ P` into `P \ Q` and obeys the fiber-sum inequality.
  refine ⟨g, ?_, ?_⟩
  · intro j hj
    have hex := hexits_diff j hj
    simp only [g, hex, ↓reduceDIte]
    exact (Nat.find_spec hex).2.1
  · intro y hy
    let L : Finset (Fin n) := (Q \ P).filter (fun j ↦ g j = y)
    let U : Finset (Fin n) := S.filter (fun u ↦ exits u ∧ g u = y)
    let V : Finset (Fin n) := insert y U
    have hynotU : y ∉ U := fun h ↦
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).1
    have hV_sub_P : V ⊆ P := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiU
      · exact (Finset.mem_sdiff.mp hy).1
      · exact (Finset.mem_inter.mp (Finset.mem_filter.mp hiU).1).2
    have hdisj : Disjoint L U := by
      rw [Finset.disjoint_left]
      intro x hxL hxU
      have hnotP := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxL).1).2
      have hP := (Finset.mem_inter.mp (Finset.mem_filter.mp hxU).1).2
      exact hnotP hP
    have hsub_pre : L ∪ U ⊆ Q.filter (fun x ↦ f x ∈ V) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxL | hxU
      · obtain ⟨hxQP, hgx⟩ := Finset.mem_filter.mp hxL
        have hex := hexits_diff x hxQP
        refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxQP).1, ?_⟩
        rcases hstep_g x y hex hgx with hfy | ⟨hfxS, hex', hgfx⟩
        · rw [hfy]; exact Finset.mem_insert_self y U
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hfxS, hex', hgfx⟩)
      · obtain ⟨hxS, hex, hgx⟩ := Finset.mem_filter.mp hxU
        refine Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hxS).1, ?_⟩
        rcases hstep_g x y hex hgx with hfy | ⟨hfxS, hex', hgfx⟩
        · rw [hfy]; exact Finset.mem_insert_self y U
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hfxS, hex', hgfx⟩)
    have hsum_le : ∑ x ∈ Q.filter (fun x ↦ f x ∈ V), t x ≤ ∑ i ∈ V, t i := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Q.filter (fun x ↦ f x ∈ V)) (t := V) (g := f) (f := t)
        (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      rw [← hfib]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hfilt : (Q.filter (fun x ↦ f x ∈ V)).filter (fun x ↦ f x = i) =
          Q.filter (fun x ↦ f x = i) := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hxQ, _⟩, hfx⟩ ↦ ⟨hxQ, hfx⟩, fun ⟨hxQ, hfx⟩ ↦ ⟨⟨hxQ, hfx ▸ hi⟩, hfx⟩⟩
      rw [hfilt]
      exact hf_le i (hV_sub_P hi)
    have hge : (∑ j ∈ L, t j) + (∑ u ∈ U, t u) ≤ ∑ x ∈ Q.filter (fun x ↦ f x ∈ V), t x := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_pre (fun x _ _ ↦ (ht x).le)
    have hV_sum : ∑ i ∈ V, t i = t y + ∑ u ∈ U, t u := Finset.sum_insert hynotU
    linarith

/-- **Principle of Domination** (Section 2.2 of `arXiv:2203.02724`):
In a minimal normalized instance `I` with ordered worst-case LPT schedule `A` and optimal
schedule `A_opt`, no processor dominates any processor. -/
theorem principle_of_domination {I : Instance m n} {A A_opt : Fin n → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt) (p q : Fin m) :
    ¬ Dominates I A A_opt p q := by
  classical
  intro hdom
  obtain ⟨hsp, f, hf_mem, hf_le⟩ := (dominates_iff I A A_opt p q).mp hdom
  obtain ⟨hm, hn, hopt, _, _, hlast⟩ := (isNormalized_iff I).mp hnorm
  obtain ⟨hsize_anti, hlpt_min⟩ := (isLPTOrdered_iff I A).mp hord
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  -- First eliminate `m = 1`.
  rcases Nat.eq_or_lt_of_le hm with hm1 | hm2
  · subst hm1
    rcases Nat.eq_or_lt_of_le hn with hn1 | hn2
    · subst hn1
      have hmem0 : (0 : Fin 1) ∈ taskSet A_opt q := by
        simp [mem_taskSet, Subsingleton.elim (A_opt 0) q]
      have hf0 := hf_mem 0 hmem0
      simp [mem_lptWithoutLast] at hf0
    · have hlt := one_lt_approxRatio_of_minimal hmin (by simp; omega)
      have h1 := approxRatio_one_proc I (by rw [hopt]; norm_num)
      linarith
  · -- Now `m ≥ 2`; write `m = m' + 1` with `0 < m'`.
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hm' : 0 < m' := by omega
    let Q : Finset (Fin n) := taskSet A_opt q
    let P : Finset (Fin n) := lptWithoutLast A p
    have ht_pos : ∀ i : Fin n, 0 < I.size i := fun i ↦ by
      linarith [one_le_size_of_normalized hnorm i]
    obtain ⟨g, hg_mem, hg_le⟩ := exists_disjoint_domination_map I.size ht_pos Q P f hf_mem hf_le
    -- Remaining tasks `rem = univ \ P`, ordered monotonically via `Fin n' ≃o rem`.
    let rem : Finset (Fin n) := Finset.univ \ P
    let n' : ℕ := rem.card
    have hlast_rem : last ∈ rem := by
      simp only [rem, P, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_lptWithoutLast, last]
      intro h; omega
    have hn' : 0 < n' := Finset.card_pos.mpr ⟨last, hlast_rem⟩
    let taskIso : Fin n' ≃o rem := rem.orderIsoOfFin rfl
    let taskEmb : Fin n' → Fin n := fun a ↦ (taskIso a).val
    have htaskEmb_strict : StrictMono taskEmb := fun a b hab ↦ taskIso.strictMono hab
    have htaskEmb_mem : ∀ a : Fin n', taskEmb a ∈ rem := fun a ↦ (taskIso a).property
    have htaskEmb_notP : ∀ a : Fin n', taskEmb a ∉ P := fun a ↦
      (Finset.mem_sdiff.mp (htaskEmb_mem a)).2
    have htaskEmb_inj : Function.Injective taskEmb := htaskEmb_strict.injective
    have htaskEmb_surj : ∀ x : Fin n, x ∉ P → ∃ a : Fin n', taskEmb a = x := by
      intro x hx
      have hx_rem : x ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      exact ⟨taskIso.symm ⟨x, hx_rem⟩, by simp [taskEmb]⟩
    -- The last index of `Fin n'` maps to `last`.
    let last' : Fin n' := ⟨n' - 1, Nat.sub_lt hn' Nat.one_pos⟩
    have htaskEmb_last : taskEmb last' = last := by
      obtain ⟨a₀, ha₀⟩ := htaskEmb_surj last (Finset.mem_sdiff.mp hlast_rem).2
      have ha₀_le : a₀ ≤ last' := by change a₀.val ≤ n' - 1; have := a₀.isLt; omega
      have h1 : last ≤ taskEmb last' := ha₀ ▸ htaskEmb_strict.monotone ha₀_le
      have h2 : taskEmb last' ≤ last := by
        change (taskEmb last').val ≤ n - 1; have := (taskEmb last').isLt; omega
      exact le_antisymm h2 h1
    -- Processor embedding `p.succAbove : Fin m' → Fin (m' + 1)` avoids `p`.
    have hproc_ne : ∀ r : Fin m', p.succAbove r ≠ p := fun r ↦ p.succAbove_ne r
    have hproc_surj : ∀ r : Fin (m' + 1), r ≠ p → ∃ r' : Fin m', p.succAbove r' = r :=
      fun r hr ↦ Fin.exists_succAbove_eq hr
    let invProc : ∀ r : Fin (m' + 1), r ≠ p → Fin m' :=
      fun r hr ↦ (hproc_surj r hr).choose
    have hinvProc_spec : ∀ (r : Fin (m' + 1)) (hr : r ≠ p), p.succAbove (invProc r hr) = r :=
      fun r hr ↦ (hproc_surj r hr).choose_spec
    have hinvProc_eq_iff : ∀ (r : Fin (m' + 1)) (hr : r ≠ p) (r' : Fin m'),
        invProc r hr = r' ↔ r = p.succAbove r' := by
      intro r hr r'
      constructor
      · intro h; rw [← h, hinvProc_spec r hr]
      · intro h; apply Fin.succAbove_right_injective; rw [hinvProc_spec r hr, h]
    -- Construct the smaller instance `J : Instance m' n'`.
    let J : Instance m' n' :=
      { speed := fun r ↦ I.speed (p.succAbove r)
        size := fun a ↦ I.size (taskEmb a)
        speed_pos := fun r ↦ I.speed_pos (p.succAbove r)
        size_nonneg := fun a ↦ I.size_nonneg (taskEmb a) }
    have hoptJ_pos : 0 < optMakespan J :=
      optMakespan_pos_of_size_pos J hm' (i := last') (by
        dsimp [J]; rw [htaskEmb_last, hlast]; norm_num)
    -- Step A: Show `optMakespan J ≤ 1` by constructing a modified schedule `S_J`.
    have hoptJ_le : optMakespan J ≤ 1 := by
      -- Map each `x ∉ P` to a target processor `target x : Fin (m' + 1)` with `target x ≠ p`.
      let target : Fin n → Fin (m' + 1) := fun x ↦
        if x ∈ Q then
          if A_opt (g x) = p then q else A_opt (g x)
        else if A_opt x = p then q else A_opt x
      have htarget_ne : ∀ x : Fin n, x ∉ P → target x ≠ p := by
        intro x hx
        dsimp [target]
        split_ifs with h1 h2 h3
        · -- `x ∈ Q` and `A_opt (g x) = p`: impossible if `p = q` because `g x ∉ Q`.
          intro hpq
          have hgx := hg_mem x (Finset.mem_sdiff.mpr ⟨h1, hx⟩)
          have hgxnotQ := (Finset.mem_sdiff.mp hgx).2
          exact hgxnotQ (mem_taskSet.mpr (h2.trans hpq.symm))
        · exact h2
        · -- `x ∉ Q` and `A_opt x = p`: impossible if `p = q`.
          intro hpq
          exact h1 (mem_taskSet.mpr (h3.trans hpq.symm))
        · exact h3
      let S_J : Fin n' → Fin m' := fun a ↦
        invProc (target (taskEmb a)) (htarget_ne (taskEmb a) (htaskEmb_notP a))
      have hSJ_makespan : makespan J S_J ≤ 1 := by
        rw [makespan_le_iff hm']
        intro r
        rw [completionTime_eq_div, div_le_one (J.speed_pos r)]
        let r₀ : Fin (m' + 1) := p.succAbove r
        have hr₀_ne_p : r₀ ≠ p := p.succAbove_ne r
        -- Rewrite `workload J S_J r` as a sum over `rem`.
        have hwk_rem : workload J S_J r =
            ∑ x ∈ rem.filter (fun x ↦ target x = r₀), I.size x := by
          rw [workload_eq_sum]
          refine Finset.sum_bij (fun a _ ↦ taskEmb a) ?_ ?_ ?_ ?_
          · intro a ha
            rw [mem_taskSet] at ha
            exact Finset.mem_filter.mpr ⟨htaskEmb_mem a,
              (hinvProc_eq_iff _ (htarget_ne (taskEmb a) (htaskEmb_notP a)) r).mp ha⟩
          · intro a _ b _ h; exact htaskEmb_inj h
          · intro x hx
            obtain ⟨hxrem, htx⟩ := Finset.mem_filter.mp hx
            obtain ⟨a, ha⟩ := htaskEmb_surj x (Finset.mem_sdiff.mp hxrem).2
            refine ⟨a, ?_, ha⟩
            rw [mem_taskSet]
            dsimp [S_J]
            rw [hinvProc_eq_iff _ (htarget_ne (taskEmb a) (htaskEmb_notP a)), ha]
            exact htx
          · intro a _; rfl
        rw [hwk_rem]
        change ∑ x ∈ rem.filter (fun x ↦ target x = r₀), I.size x ≤ I.speed r₀
        -- Split on whether `r₀ = q` or `r₀ ≠ q`.
        by_cases hrq : r₀ = q
        · -- `r₀ = q` (hence `p ≠ q` since `r₀ ≠ p`).
          rw [hrq]
          have hqp : q ≠ p := hrq ▸ hr₀_ne_p
          -- Every `x ∈ rem` with `target x = q` is either in `taskSet A_opt p \ P` or in
          -- `(Q \ P).filter (fun x ↦ A_opt (g x) = p)`.
          let D₁ : Finset (Fin n) := taskSet A_opt p \ P
          let D₂ : Finset (Fin n) := (Q \ P).filter (fun x ↦ A_opt (g x) = p)
          have hsub : rem.filter (fun x ↦ target x = q) ⊆ D₁ ∪ D₂ := by
            intro x hx
            obtain ⟨hxrem, htx⟩ := Finset.mem_filter.mp hx
            have hxnotP : x ∉ P := (Finset.mem_sdiff.mp hxrem).2
            dsimp [target] at htx
            split_ifs at htx with hQ hgp hxp
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hQ, hxnotP⟩, hgp⟩)
            · -- `x ∈ Q` and `A_opt (g x) = q`, impossible since `g x ∈ P \ Q`.
              exfalso
              have hgx := hg_mem x (Finset.mem_sdiff.mpr ⟨hQ, hxnotP⟩)
              exact (Finset.mem_sdiff.mp hgx).2 (mem_taskSet.mpr htx)
            · exact Finset.mem_union_left _
                (Finset.mem_sdiff.mpr ⟨mem_taskSet.mpr hxp, hxnotP⟩)
            · exact absurd (mem_taskSet.mpr htx) hQ
          have hdisjD : Disjoint D₁ D₂ := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            have h1 : A_opt x = p := mem_taskSet.mp (Finset.mem_sdiff.mp hx1).1
            have h2 : A_opt x = q :=
              mem_taskSet.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).1
            exact hqp (h2.symm.trans h1)
          have hD₂_le : ∑ x ∈ D₂, I.size x ≤ ∑ y ∈ taskSet A_opt p ∩ P, I.size y := by
            have hmaps : ∀ x ∈ D₂, g x ∈ taskSet A_opt p ∩ P := by
              intro x hx
              obtain ⟨hxQP, hgp⟩ := Finset.mem_filter.mp hx
              exact Finset.mem_inter.mpr ⟨mem_taskSet.mpr hgp,
                (Finset.mem_sdiff.mp (hg_mem x hxQP)).1⟩
            rw [← Finset.sum_fiberwise_of_maps_to hmaps]
            refine Finset.sum_le_sum fun y hy ↦ ?_
            have hyP : y ∈ P := (Finset.mem_inter.mp hy).2
            have hy_notQ : y ∉ Q := by
              intro hyQ
              have h1 : A_opt y = p := mem_taskSet.mp (Finset.mem_inter.mp hy).1
              have h2 : A_opt y = q := mem_taskSet.mp hyQ
              exact hqp (h2.symm.trans h1)
            refine le_trans ?_ (hg_le y (Finset.mem_sdiff.mpr ⟨hyP, hy_notQ⟩))
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ ↦ I.size_nonneg x)
            intro x hx
            obtain ⟨hxD₂, hgx⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxD₂).1, hgx⟩
          have hpart_p : (∑ x ∈ D₁, I.size x) + (∑ y ∈ taskSet A_opt p ∩ P, I.size y) =
              workload I A_opt p := by
            rw [workload_eq_sum, ← Finset.sum_union]
            · congr 1; exact Finset.sdiff_union_inter (taskSet A_opt p) P
            · exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
                (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
          have hsum_le_wp : ∑ x ∈ rem.filter (fun x ↦ target x = q), I.size x ≤
              workload I A_opt p := by
            calc ∑ x ∈ rem.filter (fun x ↦ target x = q), I.size x
                ≤ ∑ x ∈ D₁ ∪ D₂, I.size x :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ ↦ I.size_nonneg x)
              _ = (∑ x ∈ D₁, I.size x) + (∑ x ∈ D₂, I.size x) := Finset.sum_union hdisjD
              _ ≤ (∑ x ∈ D₁, I.size x) + (∑ y ∈ taskSet A_opt p ∩ P, I.size y) := by linarith
              _ = workload I A_opt p := hpart_p
          exact le_trans hsum_le_wp (le_trans (workload_le_speed_of_optimal hnorm hoptA p) hsp)
        · -- `r₀ ≠ q` and `r₀ ≠ p`.
          let D₁ : Finset (Fin n) := taskSet A_opt r₀ \ P
          let D₂ : Finset (Fin n) := (Q \ P).filter (fun x ↦ A_opt (g x) = r₀)
          have hsub : rem.filter (fun x ↦ target x = r₀) ⊆ D₁ ∪ D₂ := by
            intro x hx
            obtain ⟨hxrem, htx⟩ := Finset.mem_filter.mp hx
            have hxnotP : x ∉ P := (Finset.mem_sdiff.mp hxrem).2
            dsimp [target] at htx
            split_ifs at htx with hQ hgp hxp
            · exact absurd htx.symm hrq
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hQ, hxnotP⟩, htx⟩)
            · exact absurd htx.symm hrq
            · exact Finset.mem_union_left _
                (Finset.mem_sdiff.mpr ⟨mem_taskSet.mpr htx, hxnotP⟩)
          have hdisjD : Disjoint D₁ D₂ := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            have h1 : A_opt x = r₀ := mem_taskSet.mp (Finset.mem_sdiff.mp hx1).1
            have h2 : A_opt x = q :=
              mem_taskSet.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).1
            exact hrq (h1.symm.trans h2)
          have hD₂_le : ∑ x ∈ D₂, I.size x ≤ ∑ y ∈ taskSet A_opt r₀ ∩ P, I.size y := by
            have hmaps : ∀ x ∈ D₂, g x ∈ taskSet A_opt r₀ ∩ P := by
              intro x hx
              obtain ⟨hxQP, hgr⟩ := Finset.mem_filter.mp hx
              exact Finset.mem_inter.mpr ⟨mem_taskSet.mpr hgr,
                (Finset.mem_sdiff.mp (hg_mem x hxQP)).1⟩
            rw [← Finset.sum_fiberwise_of_maps_to hmaps]
            refine Finset.sum_le_sum fun y hy ↦ ?_
            have hyP : y ∈ P := (Finset.mem_inter.mp hy).2
            have hy_notQ : y ∉ Q := by
              intro hyQ
              have h1 : A_opt y = r₀ := mem_taskSet.mp (Finset.mem_inter.mp hy).1
              have h2 : A_opt y = q := mem_taskSet.mp hyQ
              exact hrq (h1.symm.trans h2)
            refine le_trans ?_ (hg_le y (Finset.mem_sdiff.mpr ⟨hyP, hy_notQ⟩))
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ ↦ I.size_nonneg x)
            intro x hx
            obtain ⟨hxD₂, hgx⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxD₂).1, hgx⟩
          have hpart_r : (∑ x ∈ D₁, I.size x) + (∑ y ∈ taskSet A_opt r₀ ∩ P, I.size y) =
              workload I A_opt r₀ := by
            rw [workload_eq_sum, ← Finset.sum_union]
            · congr 1; exact Finset.sdiff_union_inter (taskSet A_opt r₀) P
            · exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
                (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
          have hsum_le_wr : ∑ x ∈ rem.filter (fun x ↦ target x = r₀), I.size x ≤
              workload I A_opt r₀ := by
            calc ∑ x ∈ rem.filter (fun x ↦ target x = r₀), I.size x
                ≤ ∑ x ∈ D₁ ∪ D₂, I.size x :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ ↦ I.size_nonneg x)
              _ = (∑ x ∈ D₁, I.size x) + (∑ x ∈ D₂, I.size x) := Finset.sum_union hdisjD
              _ ≤ (∑ x ∈ D₁, I.size x) + (∑ y ∈ taskSet A_opt r₀ ∩ P, I.size y) := by linarith
              _ = workload I A_opt r₀ := hpart_r
          exact le_trans hsum_le_wr (workload_le_speed_of_optimal hnorm hoptA r₀)
      exact le_trans (optMakespan_le J S_J) hSJ_makespan
    -- Step B: Construct a valid LPT schedule `A_J` for `J` with `makespan J A_J ≥ ρ_I`.
    have hA_ne_p : ∀ a : Fin n', a ≠ last' → A (taskEmb a) ≠ p := by
      intro a ha hAp
      have hlt : taskEmb a < last := by
        rw [← htaskEmb_last]
        exact htaskEmb_strict (lt_of_le_of_ne (by
          change a.val ≤ n' - 1; have := a.isLt; omega) ha)
      have hmemP : taskEmb a ∈ P := by
        rw [mem_lptWithoutLast]
        exact ⟨hAp, by have : (taskEmb a).val < n - 1 := hlt; omega⟩
      exact htaskEmb_notP a hmemP
    -- Choose a minimizing processor `r_last : Fin m'` for task `last'`.
    let costLast : Fin m' → ℝ := fun r ↦
      (workloadWithoutLast I A (p.succAbove r) + 1) / I.speed (p.succAbove r)
    obtain ⟨r_last, _, hr_last⟩ :=
      Finset.exists_min_image Finset.univ costLast (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm'⟩⟩)
    let A_J : Fin n' → Fin m' := fun a ↦
      if ha : a = last' then r_last else invProc (A (taskEmb a)) (hA_ne_p a ha)
    have hpw_J : ∀ (a : Fin n') (r : Fin m'),
        prefixWorkload J A_J (Equiv.refl _) a r =
          prefixWorkload I A (Equiv.refl _) (taskEmb a) (p.succAbove r) := by
      intro a r
      rw [prefixWorkload_refl, prefixWorkload_refl]
      refine Finset.sum_bij (fun b _ ↦ taskEmb b) ?_ ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have hbne : b ≠ last' := ne_of_lt (lt_of_lt_of_le hb.1 (by
          change a.val ≤ n' - 1; have := a.isLt; omega))
        have hAb : A (taskEmb b) = p.succAbove r := by
          have h := hb.2
          simp only [A_J, hbne, ↓reduceDIte] at h
          exact (hinvProc_eq_iff _ (hA_ne_p b hbne) r).mp h
        exact ⟨htaskEmb_strict hb.1, hAb⟩
      · intro b₁ _ b₂ _ h; exact htaskEmb_inj h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxnotP : x ∉ P := fun hxP ↦
          hproc_ne r (hx.2.symm.trans (mem_lptWithoutLast.mp hxP).1)
        obtain ⟨b, hb⟩ := htaskEmb_surj x hxnotP
        have hba : b < a := htaskEmb_strict.lt_iff_lt.mp (hb.symm ▸ hx.1)
        have hbne : b ≠ last' := ne_of_lt (lt_of_lt_of_le hba (by
          change a.val ≤ n' - 1; have := a.isLt; omega))
        refine ⟨b, ?_, hb⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A_J, hbne, ↓reduceDIte]
        exact ⟨hba, by rw [hinvProc_eq_iff _ (hA_ne_p b hbne), hb]; exact hx.2⟩
      · intro b _; rfl
    have hAJ_lpt : IsLPTOrdered J A_J := by
      rw [isLPTOrdered_iff]
      refine ⟨fun a b hab ↦ hsize_anti (htaskEmb_strict.monotone hab), fun a r ↦ ?_⟩
      simp only [hpw_J]
      by_cases ha : a = last'
      · subst ha
        dsimp only [A_J, J]
        simp only [↓reduceDIte]
        rw [htaskEmb_last, prefixWorkload_refl_last I A hn, prefixWorkload_refl_last I A hn, hlast]
        exact hr_last r (Finset.mem_univ r)
      · have hAa : p.succAbove (A_J a) = A (taskEmb a) := by
          simp only [A_J, ha, ↓reduceDIte, hinvProc_spec]
        dsimp [J]
        rw [hAa]
        exact hlpt_min (taskEmb a) (p.succAbove r)
    -- Check that `makespan J A_J ≥ approxRatio I`.
    have hlptJ_ge : approxRatio I ≤ lptMakespan J := by
      have h1 : approxRatio I ≤ completionTime J A_J r_last := by
        have hwk_last : workload J A_J r_last =
            workloadWithoutLast I A (p.succAbove r_last) + 1 := by
          rw [workload_eq_workloadWithoutLast_add J A_J hn' r_last]
          have hlast_eq : (⟨n' - 1, Nat.sub_lt hn' Nat.one_pos⟩ : Fin n') = last' := rfl
          rw [hlast_eq]
          have hAj_last : A_J last' = r_last := by simp [A_J]
          simp only [hAj_last, ↓reduceIte]
          have hsz : J.size last' = 1 := by dsimp [J]; rw [htaskEmb_last, hlast]
          rw [hsz]
          have hwl : workloadWithoutLast J A_J r_last =
              workloadWithoutLast I A (p.succAbove r_last) := by
            rw [← prefixWorkload_refl_last J A_J hn' r_last, hlast_eq, hpw_J, htaskEmb_last,
              prefixWorkload_refl_last I A hn]
          rw [hwl]
        rw [completionTime_eq_div, hwk_last]
        exact lemma_sec21 hmin hnorm hord hmax (p.succAbove r_last)
      exact le_trans h1 (le_trans (completionTime_le_makespan J A_J r_last)
        (makespan_le_lptMakespan hAJ_lpt.toIsLPTSchedule))
    have hratioJ_ge : approxRatio I ≤ approxRatio J := by
      rw [approxRatio_eq_div J]
      have hge1 : lptMakespan J ≤ lptMakespan J / optMakespan J :=
        le_div_iff₀ hoptJ_pos |>.mpr (mul_le_of_le_one_right
          (le_trans (optMakespan_nonneg J) (optMakespan_le_lptMakespan J hm')) hoptJ_le)
      exact le_trans hlptJ_ge hge1
    -- Contradict minimality of `I` since `m' < m' + 1` and `n' ≤ n`.
    have hn'_le : n' ≤ n := by
      calc n' = rem.card := rfl
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ rem
        _ = n := by simp
    have hlt := ((isMinimal_iff I).mp hmin).2.2.2 m' n' (Nat.le_succ m') hn'_le (by simp) J
      hm' hn' hoptJ_pos
    linarith

end PrincipleOfDomination

section Section3And5Lemmas

variable {m n : ℕ}

/-- **Lemma 3, Part 1** (, Section 3 of `arXiv:2203.02724`):
In a minimal normalized instance, no processor is empty in an optimal schedule. -/
theorem lemma_sec31_opt {I : Instance m n} {A A_opt : Fin n → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt) (p : Fin m) :
    (taskSet A_opt p).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hdom : Dominates I A A_opt p p :=
    (dominates_iff I A A_opt p p).mpr
      ⟨le_rfl, id, fun j hj ↦ by simp [hemp] at hj, fun i _ ↦ by
        simp [hemp, I.size_nonneg i]⟩
  exact principle_of_domination hmin hnorm hord hmax hoptA p p hdom

/-- **Lemma 3, Part 2** (, Section 3 of `arXiv:2203.02724`):
In a minimal normalized instance with `ρ_I > 1`, every processor receives at least one task
before the final task in the LPT schedule (`T'_I(p) ≠ ∅`). -/
theorem lemma_sec31_lpt {I : Instance m n} {A A_opt : Fin n → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt) (hρ : 1 < approxRatio I) (p : Fin m) :
    (lptWithoutLast A p).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hw0 : workloadWithoutLast I A p = 0 := workloadWithoutLast_eq_zero_of_empty I A hemp
  have hsec21 := lemma_sec21 hmin hnorm hord hmax p
  rw [hw0, zero_add] at hsec21
  have hsp_lt : I.speed p < 1 := by
    have h1 : 1 < 1 / I.speed p := lt_of_lt_of_le hρ hsec21
    rwa [one_lt_div (I.speed_pos p)] at h1
  obtain ⟨j, hj⟩ := lemma_sec31_opt hmin hnorm hord hmax hoptA p
  have hw_ge : 1 ≤ workload I A_opt p :=
    le_trans (one_le_size_of_normalized hnorm j) (size_le_workload I A_opt hj)
  have hle_sp := workload_le_speed_of_optimal hnorm hoptA p
  linarith

/-- **Lemma 4** (, Section 3 of `arXiv:2203.02724`):
If `I` is minimal (and normalized) with `m ≥ 2`, then the fastest processor receives at least
two tasks in the optimal schedule (`|T*_I(1)| ≥ 2`). -/
theorem lemma_sec32 {I : Instance m n} {A A_opt : Fin n → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt) (hm2 : 2 ≤ m) :
    2 ≤ (taskSet A_opt ⟨0, by omega⟩).card := by
  obtain ⟨hm, hn, _, hspeed, hsize, _⟩ := (isNormalized_iff I).mp hnorm
  obtain ⟨_, hlpt_min⟩ := (isLPTOrdered_iff I A).mp hord
  let p0 : Fin m := ⟨0, hm⟩
  change 2 ≤ (taskSet A_opt p0).card
  have hρ : 1 < approxRatio I := one_lt_approxRatio_of_minimal hmin (by simp; omega)
  have hne_opt := lemma_sec31_opt hmin hnorm hord hmax hoptA p0
  have hcard_ge1 : 1 ≤ (taskSet A_opt p0).card := Finset.card_pos.mpr hne_opt
  by_contra hlt2
  have hcard1 : (taskSet A_opt p0).card = 1 := by omega
  obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hcard1
  -- Since `T'_I` is nonempty on all `m ≥ 2` processors, `n - 1 ≥ m ≥ 2`, so `0 < n - 1`.
  have hsum_card := sum_card_lptWithoutLast A hn
  have hge_m : m ≤ n - 1 := by
    rw [← hsum_card]
    calc m = ∑ _p : Fin m, 1 := by simp
      _ ≤ ∑ p : Fin m, (lptWithoutLast A p).card := Finset.sum_le_sum fun p _ ↦
          Finset.card_pos.mpr (lemma_sec31_lpt hmin hnorm hord hmax hoptA hρ p)
  let t0 : Fin n := ⟨0, hn⟩
  let p1 : Fin m := A t0
  have ht0_mem : t0 ∈ lptWithoutLast A p1 := by
    rw [mem_lptWithoutLast]
    exact ⟨rfl, by dsimp [t0]; omega⟩
  -- Since LPT assigned task `0` first to `p1` when all processors were empty, `s(p1) = s(0)`.
  have hsp_eq : I.speed p1 = I.speed p0 := by
    have hpw0 : ∀ r : Fin m, prefixWorkload I A (Equiv.refl _) t0 r = 0 := by
      intro r
      rw [prefixWorkload_refl]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_filter] at hx
      exact absurd hx.2.1 (not_lt.mpr (Fin.le_iff_val_le_val.mpr (Nat.zero_le x.val)))
    have hstep := hlpt_min t0 p0
    simp only [hpw0, zero_add] at hstep
    have ht0_pos : 0 < I.size t0 := by linarith [one_le_size_of_normalized hnorm t0]
    have hle1 : I.speed p0 ≤ I.speed p1 := by
      have h := (div_le_div_iff₀ (I.speed_pos p1) (I.speed_pos p0)).mp hstep
      exact le_of_mul_le_mul_left (by linarith) ht0_pos
    have hle2 : I.speed p1 ≤ I.speed p0 :=
      hspeed (Fin.le_iff_val_le_val.mpr (Nat.zero_le p1.val))
    exact le_antisymm hle2 hle1
  -- Processor `p1` dominates `p0` via `f _ = t0`.
  have hdom : Dominates I A A_opt p1 p0 := by
    rw [dominates_iff]
    refine ⟨le_of_eq hsp_eq, fun _ ↦ t0, fun _ _ ↦ ht0_mem, fun i hi ↦ ?_⟩
    by_cases hi0 : i = t0
    · subst hi0
      rw [hj_eq]
      simp only [Finset.filter_singleton, ↓reduceIte, Finset.sum_singleton]
      exact hsize (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.val))
    · have hemp : (taskSet A_opt p0).filter (fun _ ↦ t0 = i) = ∅ := by
        ext x; simp [Ne.symm hi0]
      rw [hemp, Finset.sum_empty]
      exact I.size_nonneg i
  exact principle_of_domination hmin hnorm hord hmax hoptA p1 p0 hdom

/-- **Lemma 15** (, Section 5 of `arXiv:2203.02724`):
If `I = (m, n, s, t)` is minimal (and normalized) with `ρ_I > 1`, then
`n ≤ ∑_i t(i) ≤ (m - 1) / (ρ_I - 1)`. -/
theorem lemma_lem15 {I : Instance m n} {A A_opt : Fin n → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt) (hρ : 1 < approxRatio I) :
    (n : ℝ) ≤ ∑ i : Fin n, I.size i ∧
      ∑ i : Fin n, I.size i ≤ ((m : ℝ) - 1) / (approxRatio I - 1) := by
  obtain ⟨_, hn, _, _, _, hlast⟩ := (isNormalized_iff I).mp hnorm
  have hn_le : (n : ℝ) ≤ ∑ i : Fin n, I.size i := by
    calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin n, I.size i := Finset.sum_le_sum fun i _ ↦ one_le_size_of_normalized hnorm i
  have hsum_le_speed : ∑ i : Fin n, I.size i ≤ ∑ p : Fin m, I.speed p := by
    rw [← sum_workload I A_opt]
    exact Finset.sum_le_sum fun p _ ↦ workload_le_speed_of_optimal hnorm hoptA p
  have hrho_speed : approxRatio I * ∑ p : Fin m, I.speed p ≤
      (∑ i : Fin n, I.size i) + (m : ℝ) - 1 := by
    rw [Finset.mul_sum]
    have h1 : ∑ p : Fin m, approxRatio I * I.speed p ≤
        ∑ p : Fin m, (workloadWithoutLast I A p + 1) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      exact (le_div_iff₀ (I.speed_pos p)).mp (lemma_sec21 hmin hnorm hord hmax p)
    rw [Finset.sum_add_distrib, sum_workloadWithoutLast I A hn, hlast] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    linarith
  have hrho_pos : 0 < approxRatio I := by linarith
  have hrho_t : approxRatio I * ∑ i : Fin n, I.size i ≤
      (∑ i : Fin n, I.size i) + (m : ℝ) - 1 :=
    le_trans (mul_le_mul_of_nonneg_left hsum_le_speed hrho_pos.le) hrho_speed
  refine ⟨hn_le, ?_⟩
  rw [le_div_iff₀ (by linarith : 0 < approxRatio I - 1)]
  linarith

end Section3And5Lemmas

end Papers.arxiv_2203_02724
