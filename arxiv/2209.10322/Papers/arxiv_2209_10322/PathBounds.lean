module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Brihaye, Sophie Pinchinat, Alexandre
   Terefenko, "Adversarial Formal Semantics of Attack Trees and Related Problems",
   arXiv:2209.10322, https://arxiv.org/abs/2209.10322, DOI:
   https://doi.org/10.4204/EPTCS.370.11. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10322.LeafAutomaton
public import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG

/-!
# Shortest-Path and No-Repeat Branch Length Bounds

Using the monotone, idempotent leaf-bit automaton from `LeafAutomaton`, this module proves:

* `length_le_card_mul_numLeaves_of_no_repeat`: any valid path in a finite transition system `ts`
  whose strict prefixes never reach `everMem τ = true` and never repeat `(s, m)`, while the full
  path reaches `everMem τ = true`, has length `≤ |S| × numLeaves(τ)`.
* `exists_mem_pathSemantics_length_le`: if `Paths_S(τ)` is non-empty on a finite transition system
  `ts`, there exists a witnessing path `π ∈ Paths_S(τ)` of length `|π| ≤ |S| × numLeaves(τ)`.
-/

public section

namespace Papers.arxiv_2209_10322

universe u v

section PathBounds

variable {S : Type u} {PropVar : Type v}

/-- **General no-repeat branch length bound via idempotence and monotone leaf-bit chains**:
any valid path `π` in a finite transition system `ts` whose strict prefixes never reach
`everMem τ = true` and never repeat `(π[t], m_t)`, while `π` reaches `everMem τ = true`,
satisfies `π.length ≤ |S| × numLeaves(τ)`. -/
theorem length_le_card_mul_numLeaves_of_no_repeat [Fintype S]
    (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar)
    {π : List S} (hpath : ts.IsPath π)
    (hever_end : everMem τ (runMem ts τ π).2.2 = true)
    (hever_lt : ∀ t : ℕ, t + 1 < π.length →
      everMem τ (runMem ts τ (π.take (t + 1))).2.2 = false)
    (hinj : ∀ (i j : Fin π.length), i.val + 1 < π.length → j.val + 1 < π.length →
      π[i.val] = π[j.val] →
      (runMem ts τ (π.take (i.val + 1))).2.2 = (runMem ts τ (π.take (j.val + 1))).2.2 → i = j) :
    π.length ≤ Fintype.card S * τ.numLeaves := by
  classical
  have hpos : 0 < π.length := List.length_pos_iff.mpr hpath.ne_nil
  let mAt : Fin π.length → List Bool := fun t => (runMem ts τ (π.take (t.val + 1))).2.2
  have hmAt_len : ∀ t, (mAt t).length = τ.numLeaves := fun t =>
    (runMem_length_and_ever ts τ _).1
  have hmAt_step : ∀ (t : ℕ) (ht : t + 1 < π.length),
      runMem ts τ (π.take (t + 2)) = stepMem ts τ true (mAt ⟨t, by omega⟩) π[t + 1] := by
    intro t ht
    rw [List.take_succ_eq_append_getElem ht, runMem_append_singleton]
  have hmono : ∀ (i j : Fin π.length), i.val ≤ j.val → MemLe (mAt i) (mAt j) := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing j with
    | zero =>
      have : i = j := Fin.ext (by omega)
      subst this
      exact MemLe.refl _
    | succ d ih =>
      have hj' : i.val + d < π.length := by omega
      have hstep_le : MemLe (mAt ⟨i.val + d, hj'⟩) (mAt j) := by
        have hlt_step : i.val + d + 1 < π.length := by omega
        have heq : j = ⟨i.val + d + 1, hlt_step⟩ := Fin.ext (by omega)
        rw [heq]
        have hstep := hmAt_step (i.val + d) hlt_step
        have hm' : mAt ⟨i.val + d + 1, hlt_step⟩ =
            (stepMem ts τ true (mAt ⟨i.val + d, hj'⟩) π[i.val + d + 1]).2.2 :=
          congrArg (fun p => p.2.2) hstep
        rw [hm']
        exact memLe_stepMem ts τ true _ _ (hmAt_len _)
      exact (ih ⟨i.val + d, hj'⟩ (Nat.le_add_right i.val d) rfl).trans hstep_le
  have hchain_eq : ∀ (i j : Fin π.length), (mAt i).count true = (mAt j).count true →
      mAt i = mAt j := by
    intro i j hcnt
    by_contra hne_m
    rcases le_total i.val j.val with hij | hji
    · exact absurd hcnt (ne_of_lt (count_true_lt_of_memLe_ne (hmono i j hij) hne_m))
    · exact absurd hcnt.symm (ne_of_lt (count_true_lt_of_memLe_ne (hmono j i hji) (Ne.symm hne_m)))
  by_cases h1 : π.length = 1
  · have hScard : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨π[0]⟩
    have hLcard : 1 ≤ τ.numLeaves := AttackTree.one_le_numLeaves τ
    have : 1 ≤ Fintype.card S * τ.numLeaves := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  · have hforbid : ∀ (w : Fin τ.numLeaves),
        ∃ v : S, ∀ (t : Fin (π.length - 1)),
          (mAt ⟨t.val, by omega⟩).count true = w.val → π[t.val]'(by omega) ≠ v := by
      intro w
      by_cases hexw : ∃ t : Fin (π.length - 1), (mAt ⟨t.val, by omega⟩).count true = w.val
      · let S_w : Finset (Fin (π.length - 1)) :=
          Finset.univ.filter (fun t => (mAt ⟨t.val, by omega⟩).count true = w.val)
        have hSw_ne : S_w.Nonempty := by
          obtain ⟨t, ht⟩ := hexw
          exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
        let t_max := S_w.max' hSw_ne
        have ht_max_w : (mAt ⟨t_max.val, by omega⟩).count true = w.val :=
          (Finset.mem_filter.mp (Finset.max'_mem S_w hSw_ne)).2
        have ht_next_lt : t_max.val + 1 < π.length := by omega
        have hstrict : mAt ⟨t_max.val, by omega⟩ ≠ mAt ⟨t_max.val + 1, ht_next_lt⟩ := by
          intro heq
          by_cases hlast : t_max.val + 1 < π.length - 1
          · let t' : Fin (π.length - 1) := ⟨t_max.val + 1, hlast⟩
            have ht'_mem : t' ∈ S_w := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [← heq]
              exact ht_max_w
            have hle' := Finset.le_max' S_w t' ht'_mem
            change t_max.val + 1 ≤ t_max.val at hle'
            omega
          · have htake_all : π.take (t_max.val + 1 + 1) = π :=
              List.take_of_length_le (by omega)
            have hev_prev : everMem τ (mAt ⟨t_max.val, by omega⟩) = false :=
              hever_lt t_max.val ht_next_lt
            have hev_end' : everMem τ (mAt ⟨t_max.val + 1, ht_next_lt⟩) = true := by
              simpa [mAt, htake_all] using hever_end
            rw [heq, hev_end'] at hev_prev
            exact Bool.noConfusion hev_prev
        refine ⟨π[t_max.val + 1]'ht_next_lt, fun t ht hv_eq => ?_⟩
        have hm_eq : mAt ⟨t.val, by omega⟩ = mAt ⟨t_max.val, by omega⟩ :=
          hchain_eq _ _ (ht.trans ht_max_w.symm)
        have hnext_eq : mAt ⟨t_max.val + 1, ht_next_lt⟩ =
            (stepMem ts τ true (mAt ⟨t_max.val, by omega⟩) (π[t_max.val + 1]'ht_next_lt)).2.2 :=
          congrArg (fun p => p.2.2) (hmAt_step t_max.val ht_next_lt)
        have hidem_nat : ∀ (n : ℕ) (hn : n < π.length),
            (stepMem ts τ true (mAt ⟨n, hn⟩) π[n]).2.2 = mAt ⟨n, hn⟩ := by
          intro n hn
          cases n with
          | zero =>
            have htake1 : π.take 1 = [π[0]] := by
              rw [List.take_succ_eq_append_getElem hpos, List.take_zero, List.nil_append]
            have hm0 : mAt ⟨0, hn⟩ = (stepMem ts τ true (initMem τ) π[0]).2.2 := by
              simp [mAt, htake1, runMem_singleton]
            have hid0 := congrArg (fun p => p.2.2)
              (stepMem_idempotent ts τ true (initMem τ) π[0])
            simpa [hm0] using hid0
          | succ k =>
            have hprev := hmAt_step k hn
            have hmk : mAt ⟨k + 1, hn⟩ =
                (stepMem ts τ true (mAt ⟨k, by omega⟩) (π[k + 1]'hn)).2.2 :=
              congrArg (fun p => p.2.2) hprev
            have hidk := congrArg (fun p => p.2.2)
              (stepMem_idempotent ts τ true (mAt ⟨k, by omega⟩) (π[k + 1]'hn))
            simpa [hmk] using hidk
        have hidem := hidem_nat t.val (by omega)
        apply hstrict
        rw [hnext_eq, ← hv_eq, ← hm_eq, hidem]
      · exact ⟨π[0], fun t ht => (hexw ⟨t, ht⟩).elim⟩
    let weightOf : Fin (π.length - 1) → Fin τ.numLeaves := fun t =>
      ⟨(mAt ⟨t.val, by omega⟩).count true,
        count_true_lt_numLeaves_of_everMem_false τ (hmAt_len _)
          (hever_lt t.val (by omega))⟩
    have hfiber : ∀ w : Fin τ.numLeaves,
        (Finset.univ.filter fun t : Fin (π.length - 1) => weightOf t = w).card ≤
          Fintype.card S - 1 := by
      intro w
      obtain ⟨v, hv⟩ := hforbid w
      let f : Fin (π.length - 1) → S := fun t => π[t.val]'(by omega)
      have hinj_on : Set.InjOn f
          ↑(Finset.univ.filter fun t : Fin (π.length - 1) => weightOf t = w) := by
        intro t₁ ht₁ t₂ ht₂ hfeq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        have ht₁_lt : t₁.val < π.length := by omega
        have ht₂_lt : t₂.val < π.length := by omega
        have hcnt : (mAt ⟨t₁.val, ht₁_lt⟩).count true = (mAt ⟨t₂.val, ht₂_lt⟩).count true := by
          have := congrArg Fin.val (ht₁.trans ht₂.symm)
          simpa [weightOf] using this
        have hmeq := hchain_eq ⟨t₁.val, ht₁_lt⟩ ⟨t₂.val, ht₂_lt⟩ hcnt
        have hfin : (⟨t₁.val, ht₁_lt⟩ : Fin π.length) = ⟨t₂.val, ht₂_lt⟩ :=
          hinj ⟨t₁.val, ht₁_lt⟩ ⟨t₂.val, ht₂_lt⟩
            (by have := t₁.isLt; simp only; omega)
            (by have := t₂.isLt; simp only; omega) hfeq hmeq
        exact Fin.ext (congrArg (fun x : Fin π.length => x.val) hfin)
      have hsub : (Finset.univ.filter fun t : Fin (π.length - 1) => weightOf t = w).image f ⊆
          Finset.univ.erase v := by
        intro u hu
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        exact hv t (congrArg Fin.val ht)
      calc (Finset.univ.filter fun t : Fin (π.length - 1) => weightOf t = w).card
          = ((Finset.univ.filter fun t : Fin (π.length - 1) => weightOf t = w).image f).card :=
              (Finset.card_image_of_injOn hinj_on).symm
        _ ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
        _ = Fintype.card S - 1 := Finset.card_erase_of_mem (Finset.mem_univ v)
    have htotal : π.length - 1 ≤ τ.numLeaves * (Fintype.card S - 1) := by
      have hcard_eq : (Finset.univ : Finset (Fin (π.length - 1))).card =
          ∑ w : Fin τ.numLeaves,
            (Finset.univ.filter fun t : Fin (π.length - 1) => weightOf t = w).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := weightOf) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      have hsum_le : ∑ w : Fin τ.numLeaves,
            (Finset.univ.filter fun t : Fin (π.length - 1) => weightOf t = w).card ≤
          ∑ _w : Fin τ.numLeaves, (Fintype.card S - 1) :=
        Finset.sum_le_sum fun w _ => hfiber w
      simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_const,
        smul_eq_mul] at hcard_eq hsum_le
      omega
    have hScard : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨π[0]⟩
    have hLcard : 1 ≤ τ.numLeaves := AttackTree.one_le_numLeaves τ
    have hmul : τ.numLeaves * (Fintype.card S - 1) + 1 ≤ Fintype.card S * τ.numLeaves := by
      have : Fintype.card S = (Fintype.card S - 1) + 1 := by omega
      calc τ.numLeaves * (Fintype.card S - 1) + 1
          ≤ τ.numLeaves * (Fintype.card S - 1) + τ.numLeaves := by omega
        _ = τ.numLeaves * ((Fintype.card S - 1) + 1) := by ring
        _ = Fintype.card S * τ.numLeaves := by rw [← this, Nat.mul_comm]
    omega

/-- **Shortest-path length bound for path semantics** (supports `PNE ∈ NP`):
if `Paths_S(τ)` is non-empty on a finite transition system `ts`, then there exists a path
`π ∈ Paths_S(τ)` of length `|π| ≤ |S| × numLeaves(τ)`. -/
theorem exists_mem_pathSemantics_length_le [Fintype S] (ts : TransitionSystem S PropVar)
    (τ : AttackTree PropVar) (hne : (pathSemantics ts τ).Nonempty) :
    ∃ π ∈ pathSemantics ts τ, π.length ≤ Fintype.card S * τ.numLeaves := by
  classical
  have hex : ∃ n : ℕ, ∃ π ∈ pathSemantics ts τ, π.length = n := by
    obtain ⟨π, hπ⟩ := hne
    exact ⟨π.length, π, hπ, rfl⟩
  let L := Nat.find hex
  obtain ⟨π, hπ, hlen⟩ := Nat.find_spec hex
  have hpath := pathSemantics_subset_paths ts τ hπ
  have hever_end : everMem τ (runMem ts τ π).2.2 = true :=
    (runMem_length_and_ever ts τ π).2.symm.trans
      ((runMem_iff_pathSemantics ts τ π hpath).2.mpr ⟨π, List.prefix_rfl, hπ⟩)
  have hever_lt : ∀ (t : ℕ) (ht : t + 1 < π.length),
      everMem τ (runMem ts τ (π.take (t + 1))).2.2 = false := by
    intro t ht
    cases hval : everMem τ (runMem ts τ (π.take (t + 1))).2.2
    · rfl
    · exfalso
      have hwt : ts.IsPath (π.take (t + 1)) :=
        IsStepChain.of_prefix hpath (List.take_prefix _ _) (by simp [hpath.ne_nil])
      have hev_true : (runMem ts τ (π.take (t + 1))).2.1 = true :=
        (runMem_length_and_ever ts τ _).2.trans hval
      obtain ⟨π', hpref', hmem'⟩ := (runMem_iff_pathSemantics ts τ _ hwt).2.mp hev_true
      have hlt : π'.length < L := by
        have := hpref'.length_le
        simp only [List.length_take] at this
        omega
      exact Nat.find_min hex hlt ⟨π', hmem', rfl⟩
  have hinj : ∀ (i j : Fin π.length), i.val + 1 < π.length → j.val + 1 < π.length →
      π[i.val] = π[j.val] →
      (runMem ts τ (π.take (i.val + 1))).2.2 = (runMem ts τ (π.take (j.val + 1))).2.2 → i = j := by
    intro i j hi hj hpos_eq hm_eq
    by_contra hne_ij
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hj hi hpos_eq.symm hm_eq.symm (Ne.symm hne_ij) (by omega)
    let π' := π.take (i.val + 1) ++ π.drop (j.val + 1)
    have hπ'_len : π'.length < L := by
      simp only [π', List.length_append, List.length_take, List.length_drop]
      omega
    have hπ'_path : ts.IsPath π' := by
      have hp₁ : ts.IsPath (π.take (i.val + 1)) :=
        IsStepChain.of_prefix hpath (List.take_prefix _ _) (by simp [hpath.ne_nil])
      have hp₂ : ts.IsPath (π.drop j.val) :=
        IsStepChain.of_suffix hpath (List.drop_suffix j.val π) (by
          intro h; rw [List.drop_eq_nil_iff] at h; omega)
      have htake_eq : π.take (i.val + 1) = π.take i.val ++ [π[i.val]] :=
        List.take_succ_eq_append_getElem i.isLt
      have hdrop_eq : π.drop j.val = π[j.val] :: π.drop (j.val + 1) :=
        List.drop_eq_getElem_cons j.isLt
      have hmem_cat : π' ∈ syncConcatSet ts.paths ts.paths := by
        refine ⟨π.take i.val, π[i.val], π.drop (j.val + 1), htake_eq ▸ hp₁,
          hpos_eq ▸ hdrop_eq ▸ hp₂, ?_⟩
        simp only [π', htake_eq, List.append_assoc, List.cons_append, List.nil_append]
      exact syncConcatSet_subset_isStepChain (fun _ h => h) (fun _ h => h) π' hmem_cat
    have hdrop_ne : π.drop (j.val + 1) ≠ [] := by
      intro h; rw [List.drop_eq_nil_iff] at h; omega
    have hrun_eq : runMem ts τ π' = runMem ts τ π := by
      have haux : ∀ (s : List S), s ≠ [] →
          runMem ts τ (π.take (i.val + 1) ++ s) = runMem ts τ (π.take (j.val + 1) ++ s) := by
        intro s hs
        induction s using List.reverseRecOn with
        | nil => exact (hs rfl).elim
        | append_singleton u a ihu =>
          rw [← List.append_assoc, runMem_append_singleton, ← List.append_assoc,
            runMem_append_singleton]
          cases u with
          | nil =>
            simp only [List.append_nil]
            exact congrArg (fun m => stepMem ts τ true m a) hm_eq
          | cons b bs =>
            rw [ihu (List.cons_ne_nil _ _)]
      have htake_drop : π.take (j.val + 1) ++ π.drop (j.val + 1) = π :=
        List.take_append_drop (j.val + 1) π
      simpa [π', htake_drop] using haux (π.drop (j.val + 1)) hdrop_ne
    have hπ'_mem : π' ∈ pathSemantics ts τ := by
      rw [← (runMem_iff_pathSemantics ts τ π' hπ'_path).1, hrun_eq,
        (runMem_iff_pathSemantics ts τ π hpath).1]
      exact hπ
    exact Nat.find_min hex hπ'_len ⟨π', hπ'_mem, rfl⟩
  exact ⟨π, hπ, length_le_card_mul_numLeaves_of_no_repeat ts τ hpath hever_end hever_lt hinj⟩

end PathBounds

end Papers.arxiv_2209_10322
