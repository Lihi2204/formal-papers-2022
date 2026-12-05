module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01301.CounterMachines

import Cslib.Computability.Automata.EpsilonNA.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
# Regular Trace Characterization and Semilinearity for `NCM`

This module proves the virtual 1-reversal regular trace characterization for `NCM`
(`ncm_trace_char`) and semilinearity of `NCM` (`isSemilinearFamily_ncmFamily`, Ibarra 1978).

## Main results

- `ncm_trace_char`: regular trace encoding of `NCM` languages (`main.tex:364-385`).
- `isSemilinearFamily_ncmFamily`: `NCM` is a semilinear family.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata


/-- Trace transition relation on `TraceState Q k l` associated with an `NCM Q A k`. -/
private def ncmTraceTr {Q A : Type} {k : ℕ} (M : NCM Q A k)
    (s : TraceState Q k M.revBound) (lbl : Option (A ⊕ (SubIdx k M.revBound × Bool)))
    (s' : TraceState Q k M.revBound) : Prop :=
  match s, s' with
  | .sim q dr ph, .emit nextQ ops idx dr' ph' =>
      idx = ⟨0, Nat.zero_lt_succ k⟩ ∧ dr' = dr ∧ ph' = ph ∧
      ∃ inp : Option A, lbl = inp.map Sum.inl ∧ M.Tr q inp (phIsPos ph) nextQ ops
  | .emit nextQ ops idx dr ph, .emit nextQ' ops' idx' dr' ph' =>
      nextQ' = nextQ ∧ ops' = ops ∧
      ∃ hlt : idx.1 < k,
        idx'.1 = idx.1 + 1 ∧
        ∃ out : Option (SubIdx k M.revBound × Bool),
          lbl = out.map Sum.inr ∧ EmitStep ⟨idx.1, hlt⟩ (ops ⟨idx.1, hlt⟩) dr ph out dr' ph'
  | .emit nextQ _ idx dr ph, .sim q' dr' ph' =>
      idx.1 = k ∧ lbl = none ∧ q' = nextQ ∧ dr' = dr ∧ ph' = ph
  | .sim q _ ph, .drain ph' =>
      q ∈ M.accept ∧ lbl = none ∧ ph' = ph
  | .drain ph, .drain ph' =>
      ∃ out : SubIdx k M.revBound × Bool, lbl = some (Sum.inr out) ∧ DrainStep ph out ph'
  | _, _ => False

private def tracePhase {Q : Type} {k l : ℕ} : TraceState Q k l → (SubIdx k l → SubPhase)
  | .sim _ _ ph => ph
  | .emit _ _ _ _ ph => ph
  | .drain ph => ph

private theorem ncmTraceTr_phaseCompat {Q A : Type} {k : ℕ} (M : NCM Q A k)
    {s₁ s₂ : TraceState Q k M.revBound} {lbl : Option (A ⊕ (SubIdx k M.revBound × Bool))}
    (h : ncmTraceTr M s₁ lbl s₂) (u : SubIdx k M.revBound) :
    PhaseCompat u (tracePhase s₁ u) (tracePhase s₂ u) lbl.toList := by
  cases s₁ <;> cases s₂ <;> simp only [ncmTraceTr] at h
  · rcases h with ⟨_, _, hph, inp, rfl, _⟩
    subst hph
    cases inp with
    | none => exact phaseCompat_nil u _
    | some a =>
      have h1 : (Sum.inr (u, false) : A ⊕ (SubIdx k M.revBound × Bool)) ≠ Sum.inl a := by
        intro h; cases h
      have h2 : (Sum.inr (u, true) : A ⊕ (SubIdx k M.revBound × Bool)) ≠ Sum.inl a := by
        intro h; cases h
      exact phaseCompat_of_unchanged u _ _ (parikh_singleton_ne h1) (parikh_singleton_ne h2)
  · rcases h with ⟨_, rfl, hph⟩
    subst hph
    exact phaseCompat_nil u _
  · rcases h with ⟨_, rfl, _, rfl, hph⟩
    subst hph
    exact phaseCompat_nil u _
  · rename_i nq ops idx dr ph nq' ops' idx' dr' ph'
    rcases h with ⟨_, _, hlt, _, out, rfl, hstep⟩
    rcases hstep with ⟨_, _, hstep⟩
    cases hop : ops ⟨idx.1, hlt⟩ <;> simp only [hop] at hstep
    · rcases hstep with ⟨rfl, hph⟩
      subst hph
      exact phaseCompat_nil u _
    · rcases hstep with ⟨hlt', hph, rfl, rfl⟩
      by_cases hu : u = (⟨idx.1, hlt⟩, ⟨_, hlt'⟩)
      · subst hu
        simp only [tracePhase, Function.update_self]
        exact phaseCompat_of_inc _ hph
      · simp only [tracePhase, Function.update_of_ne hu]
        have h1 : (Sum.inr (u, false) : A ⊕ (SubIdx k M.revBound × Bool)) ≠
            Sum.inr ((⟨idx.1, hlt⟩, ⟨_, hlt'⟩), false) := by
          intro h; injection h with h; exact hu (Prod.mk.inj h).1
        have h2 : (Sum.inr (u, true) : A ⊕ (SubIdx k M.revBound × Bool)) ≠
            Sum.inr ((⟨idx.1, hlt⟩, ⟨_, hlt'⟩), false) := by
          intro h; injection h with h; exact Bool.noConfusion (Prod.mk.inj h).2
        exact phaseCompat_of_unchanged u _ _ (parikh_singleton_ne h1) (parikh_singleton_ne h2)
    · rcases hstep with ⟨j, hph, rfl, hupd⟩
      by_cases hu : u = (⟨idx.1, hlt⟩, j)
      · subst hu
        rcases hupd with rfl | rfl
        · simp only [tracePhase, Function.update_self]
          exact phaseCompat_of_dec _ hph (Or.inl rfl)
        · simp only [tracePhase, Function.update_self]
          exact phaseCompat_of_dec _ hph (Or.inr rfl)
      · have h1 : (Sum.inr (u, false) : A ⊕ (SubIdx k M.revBound × Bool)) ≠
            Sum.inr ((⟨idx.1, hlt⟩, j), true) := by
          intro h; injection h with h; exact Bool.noConfusion (Prod.mk.inj h).2
        have h2 : (Sum.inr (u, true) : A ⊕ (SubIdx k M.revBound × Bool)) ≠
            Sum.inr ((⟨idx.1, hlt⟩, j), true) := by
          intro h; injection h with h; exact hu (Prod.mk.inj h).1
        rcases hupd with rfl | rfl <;>
        · simp only [tracePhase, Function.update_of_ne hu]
          exact phaseCompat_of_unchanged u _ _ (parikh_singleton_ne h1) (parikh_singleton_ne h2)
  · rcases h with ⟨out, rfl, u₀, hph, rfl, hupd⟩
    by_cases hu : u = u₀
    · subst hu
      rcases hupd with rfl | rfl
      · simp only [tracePhase, Function.update_self, Option.toList_some]
        exact phaseCompat_of_dec _ hph (Or.inl rfl)
      · simp only [tracePhase, Function.update_self, Option.toList_some]
        exact phaseCompat_of_dec _ hph (Or.inr rfl)
    · have h1 : (Sum.inr (u, false) : A ⊕ (SubIdx k M.revBound × Bool)) ≠
          Sum.inr (u₀, true) := by
        intro h; injection h with h; exact Bool.noConfusion (Prod.mk.inj h).2
      have h2 : (Sum.inr (u, true) : A ⊕ (SubIdx k M.revBound × Bool)) ≠
          Sum.inr (u₀, true) := by
        intro h; injection h with h; exact hu (Prod.mk.inj h).1
      rcases hupd with rfl | rfl <;>
      · simp only [tracePhase, Function.update_of_ne hu, Option.toList_some]
        exact phaseCompat_of_unchanged u _ _ (parikh_singleton_ne h1) (parikh_singleton_ne h2)

private theorem mtr_phaseCompat {Q A : Type} {k : ℕ} (M : NCM Q A k)
    (enfa : εNA.FinAcc (TraceState Q k M.revBound) (A ⊕ (SubIdx k M.revBound × Bool)))
    (htr_eq : enfa.Tr = ncmTraceTr M)
    {s₁ s₂ : TraceState Q k M.revBound}
    {μs : List (Option (A ⊕ (SubIdx k M.revBound × Bool)))}
    (hm : enfa.MTr s₁ μs s₂) (u : SubIdx k M.revBound) :
    PhaseCompat u (tracePhase s₁ u) (tracePhase s₂ u) μs.reduceOption := by
  induction μs generalizing s₁ with
  | nil =>
    have hs := hm.nil_eq; subst hs
    exact phaseCompat_nil u _
  | cons lbl μs ih =>
    rcases LTS.MTr.cons_iff.mp hm with ⟨s_m, htr, hm'⟩
    have hstep : ncmTraceTr M s₁ lbl s_m := htr_eq ▸ htr
    have h1 := ncmTraceTr_phaseCompat M hstep u
    have h2 := ih hm'
    have hred : (lbl :: μs).reduceOption = lbl.toList ++ μs.reduceOption := by
      cases lbl <;> simp
    rw [hred]
    exact phaseCompat_trans u h1 h2

/-- Draining all positive virtual sub-counters from an arbitrary `SubPhase` assignment `ph`
given exact remaining values `sub : SubIdx k l → ℕ`. -/
private theorem exists_drain_run {Q A : Type} {k : ℕ} (M : NCM Q A k)
    (enfa : εNA.FinAcc (TraceState Q k M.revBound) (A ⊕ (SubIdx k M.revBound × Bool)))
    (htr_eq : enfa.Tr = ncmTraceTr M)
    (sub : SubIdx k M.revBound → ℕ) (ph : SubIdx k M.revBound → SubPhase)
    (hmatch : ∀ u, decide (sub u ≠ 0) = (ph u).isPos) :
    ∃ (phEnd : SubIdx k M.revBound → SubPhase)
      (μs : List (Option (A ⊕ (SubIdx k M.revBound × Bool)))),
      enfa.MTr (.drain ph) μs (.drain phEnd) ∧
      (∀ u, (phEnd u).isZero = true) ∧
      eraseRightHom A (SubIdx k M.revBound × Bool) μs.reduceOption = [] ∧
      (∀ u, parikh μs.reduceOption (Sum.inr (u, false)) = 0) ∧
      (∀ u, parikh μs.reduceOption (Sum.inr (u, true)) = sub u) := by
  classical
  have haux : ∀ (N : ℕ) (sub : SubIdx k M.revBound → ℕ) (ph : SubIdx k M.revBound → SubPhase),
      (∑ u : SubIdx k M.revBound, sub u) = N →
      (∀ u, decide (sub u ≠ 0) = (ph u).isPos) →
      ∃ (phEnd : SubIdx k M.revBound → SubPhase)
        (μs : List (Option (A ⊕ (SubIdx k M.revBound × Bool)))),
        enfa.MTr (.drain ph) μs (.drain phEnd) ∧
        (∀ u, (phEnd u).isZero = true) ∧
        eraseRightHom A (SubIdx k M.revBound × Bool) μs.reduceOption = [] ∧
        (∀ u, parikh μs.reduceOption (Sum.inr (u, false)) = 0) ∧
        (∀ u, parikh μs.reduceOption (Sum.inr (u, true)) = sub u) := by
    intro N
    induction N with
    | zero =>
      intro sub ph hsum hm
      have h0 : ∀ u, sub u = 0 := fun u =>
        Finset.sum_eq_zero_iff.mp hsum u (Finset.mem_univ u)
      refine ⟨ph, [], (LTS.MTr.nil_iff _ _ _).mpr rfl, ?_, by simp, by simp,
        fun u => by simp [h0 u]⟩
      intro u
      have := hm u; rw [h0 u] at this
      cases hpu : ph u <;> simp [hpu] at this ⊢
    | succ N ih =>
      intro sub ph hsum hm
      have hex : ∃ u : SubIdx k M.revBound, 0 < sub u := by
        by_contra hall; push Not at hall
        have : ∑ u : SubIdx k M.revBound, sub u = 0 :=
          Finset.sum_eq_zero fun u _ => Nat.eq_zero_of_le_zero (hall u)
        omega
      rcases hex with ⟨u₀, hu₀⟩
      have hpos : (ph u₀).isPos = true := by
        simpa [Nat.ne_of_gt hu₀] using (hm u₀).symm
      have hph_u₀ : ph u₀ = .incPos ∨ ph u₀ = .decPos := by
        cases hpu : ph u₀ <;> simp [hpu] at hpos ⊢
      let sub' : SubIdx k M.revBound → ℕ := Function.update sub u₀ (sub u₀ - 1)
      let p' : SubPhase := if sub u₀ - 1 = 0 then .finalZero else .decPos
      let ph' : SubIdx k M.revBound → SubPhase := Function.update ph u₀ p'
      have hsum' : (∑ u : SubIdx k M.revBound, sub' u) = N := by
        have hsplit := Finset.add_sum_erase Finset.univ sub (Finset.mem_univ u₀)
        have hsplit' := Finset.add_sum_erase Finset.univ sub' (Finset.mem_univ u₀)
        have herase : ∑ u ∈ Finset.univ.erase u₀, sub' u = ∑ u ∈ Finset.univ.erase u₀, sub u :=
          Finset.sum_congr rfl fun u hu => Function.update_of_ne (Finset.ne_of_mem_erase hu) _ _
        have hsu0 : sub' u₀ = sub u₀ - 1 := Function.update_self _ _ _
        rw [herase, hsu0] at hsplit'
        omega
      have hm' : ∀ u, decide (sub' u ≠ 0) = (ph' u).isPos := by
        intro u
        by_cases hu : u = u₀
        · subst hu
          simp only [sub', ph', Function.update_self, p']
          split_ifs with h0 <;> simp [h0]
        · simp only [sub', ph', Function.update_of_ne hu]
          exact hm u
      obtain ⟨phEnd, μs, hm_run, hend, herase, hc0, hd⟩ := ih sub' ph' hsum' hm'
      have hstep : enfa.Tr (.drain ph) (some (Sum.inr (u₀, true))) (.drain ph') := by
        rw [htr_eq]
        refine ⟨(u₀, true), rfl, u₀, hph_u₀, rfl, ?_⟩
        dsimp only [ph', p']
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      refine ⟨phEnd, some (Sum.inr (u₀, true)) :: μs,
        LTS.MTr.cons_iff.mpr ⟨.drain ph', hstep, hm_run⟩, hend, ?_, ?_, ?_⟩
      · simp only [List.reduceOption_cons_of_some]
        rw [Language.Hom.map_cons, eraseRightHom_inr, List.nil_append, herase]
      · intro u
        rw [List.reduceOption_cons_of_some, parikh_cons, Pi.add_apply, hc0 u, add_zero]
        have hne : (Sum.inr (u, false) : A ⊕ (SubIdx k M.revBound × Bool)) ≠
            Sum.inr (u₀, true) := by
          intro h; injection h with h; exact Bool.noConfusion (Prod.mk.inj h).2
        exact parikh_singleton_ne hne
      · intro u
        rw [List.reduceOption_cons_of_some, parikh_cons, Pi.add_apply, hd u]
        by_cases hu : u = u₀
        · subst hu
          simp only [sub', Function.update_self]
          rw [parikh_singleton_self]; omega
        · have hne : (Sum.inr (u, true) : A ⊕ (SubIdx k M.revBound × Bool)) ≠
              Sum.inr (u₀, true) := by
            intro h; apply hu; injection h with h; exact (Prod.mk.inj h).1
          rw [parikh_singleton_ne hne, zero_add]
          simp [sub', Function.update_of_ne hu]
  exact haux (∑ u, sub u) sub ph rfl hmatch

/-- **Ibarra (1978) Regular Trace Characterization for `NCM`** (used in `prop1`, `main.tex:364-385`,
and **Lemma `lem0`**, `main.tex:984`): for any `L ∈ ncmFamily`, there exist `m : ℕ` and a regular
language `R` over `α ⊕ (Fin m × Bool)` such that `L` is the erased image of the words in `R` with
equal counts of `(j, false)` and `(j, true)` for every `j : Fin m`. -/
theorem ncm_trace_char {α : Type} [Finite α] {L : Language α} (hL : L ∈ ncmFamily.mem α) :
    ∃ (m : ℕ) (R : Language (α ⊕ (Fin m × Bool))),
      R.IsRegular ∧
      L = ({ w ∈ R | ∀ j : Fin m,
        parikh w (Sum.inr (j, false)) = parikh w (Sum.inr (j, true)) }).image
          (eraseRightHom α (Fin m × Bool)) := by
  rcases mem_ncmFamily_iff.mp hL with ⟨Q, hQ, k, M, rfl⟩
  classical
  let l := M.revBound
  let initDr : Fin k → CounterDir × Fin (l + 1) := fun _ => (.init, ⟨0, Nat.zero_lt_succ l⟩)
  let initPh : SubIdx k l → SubPhase := fun _ => .initZero
  let enfa : εNA.FinAcc (TraceState Q k l) (α ⊕ (SubIdx k l × Bool)) :=
    { Tr := ncmTraceTr M
      start := { .sim M.start initDr initPh }
      accept := { s | ∃ ph, s = .drain ph ∧ ∀ u, (ph u).isZero = true } }
  have hR₀_reg : (Acceptor.language enfa).IsRegular :=
    IsRegular.iff_epsilon_nfa.mpr ⟨TraceState Q k l, inferInstance, enfa, rfl⟩
  -- Step 1: Soundness of `enfa` on balanced traces.
  have hsound : ∀ (μs : List (Option (α ⊕ (SubIdx k l × Bool)))) (phEnd : SubIdx k l → SubPhase),
      (∀ u, (phEnd u).isZero = true) →
      enfa.MTr (.sim M.start initDr initPh) μs (.drain phEnd) →
      (∀ u, parikh μs.reduceOption (Sum.inr (u, false)) =
            parikh μs.reduceOption (Sum.inr (u, true))) →
      eraseRightHom α (SubIdx k l × Bool) μs.reduceOption ∈ M.language := by
    intro μs phEnd hend hm_full hbal
    -- Prove by induction on the suffix `μs₂` starting from `.sim q dr ph` with prefix `μs₁`.
    have hsim : ∀ (μs₂ μs₁ : List (Option (α ⊕ (SubIdx k l × Bool))))
        (q : Q) (dr : Fin k → CounterDir × Fin (l + 1)) (ph : SubIdx k l → SubPhase),
        enfa.MTr (.sim M.start initDr initPh) μs₁ (.sim q dr ph) →
        enfa.MTr (.sim q dr ph) μs₂ (.drain phEnd) →
        (∀ u, parikh (μs₁.reduceOption ++ μs₂.reduceOption) (Sum.inr (u, false)) =
              parikh (μs₁.reduceOption ++ μs₂.reduceOption) (Sum.inr (u, true))) →
        ∃ cEnd : NCMConfig Q k,
          M.Steps ⟨q, sumSubVal μs₁.reduceOption, fun i => (dr i).1, fun i => (dr i).2.1⟩
            (eraseRightHom α (SubIdx k l × Bool) μs₂.reduceOption) cEnd ∧
          cEnd.state ∈ M.accept := by
      -- Strong induction on `μs₂.length`.
      intro μs₂
      induction hlen : μs₂.length using Nat.strong_induction_on generalizing μs₂ with
      | _ n ih =>
        intro μs₁ q dr ph hm₁ hm₂ hbal'
        cases μs₂ with
        | nil =>
          have hEq := hm₂.nil_eq
          cases hEq
        | cons lbl μs₂' =>
          rcases LTS.MTr.cons_iff.mp hm₂ with ⟨s_m, htr, hm₂'⟩
          cases s_m with
          | sim _ _ _ => simp [enfa, ncmTraceTr] at htr
          | drain ph_m =>
            simp only [enfa, ncmTraceTr] at htr
            rcases htr with ⟨hqacc, rfl, hph_eq⟩
            subst ph_m
            -- In `.drain`, all emitted symbols are `Sum.inr _`, so `eraseRightHom` gives `[]`.
            have hdrain_erase : ∀ (νs : List (Option (α ⊕ (SubIdx k l × Bool))))
                (ph₁ : SubIdx k l → SubPhase),
                enfa.MTr (.drain ph₁) νs (.drain phEnd) →
                eraseRightHom α (SubIdx k l × Bool) νs.reduceOption = [] := by
              intro νs
              induction νs with
              | nil => intro _ _; simp
              | cons l' νs ihν =>
                intro ph₁ hmv
                rcases LTS.MTr.cons_iff.mp hmv with ⟨sm, htr', hmv'⟩
                cases sm with
                | sim _ _ _ => simp [enfa, ncmTraceTr] at htr'
                | emit _ _ _ _ _ => simp [enfa, ncmTraceTr] at htr'
                | drain ph₂ =>
                  rcases htr' with ⟨out, rfl, _⟩
                  simp only [List.reduceOption_cons_of_some]
                  rw [Language.Hom.map_cons, eraseRightHom_inr, List.nil_append]
                  exact ihν ph₂ hmv'
            have her : eraseRightHom α (SubIdx k l × Bool) (none :: μs₂').reduceOption = [] := by
              simpa using hdrain_erase μs₂' ph hm₂'
            rw [her]
            exact ⟨_, .refl _, hqacc⟩
          | emit nextQ ops idx dr_m ph_m =>
            simp only [enfa, ncmTraceTr] at htr
            rcases htr with ⟨rfl, hdr_eq, hph_eq, inp, rfl, hMtr⟩
            subst dr_m; subst ph_m
            -- Check zero-test match: `phIsPos ph i = decide (sumSubVal μs₁.reduceOption i ≠ 0)`.
            have hpref_val : ∀ u,
                parikh μs₁.reduceOption (Sum.inr (u, true)) ≤
                  parikh μs₁.reduceOption (Sum.inr (u, false)) ∧
                decide (subVal μs₁.reduceOption u ≠ 0) = (ph u).isPos := by
              intro u
              have h1 := mtr_phaseCompat M enfa rfl hm₁ u
              have h2 := mtr_phaseCompat M enfa rfl hm₂ u
              exact phaseCompat_prefix_value h1 h2 (hend u) (hbal' u)
            have hz_eq : phIsPos ph = fun i => decide (sumSubVal μs₁.reduceOption i ≠ 0) := by
              funext i
              rw [Bool.eq_iff_iff, phIsPos_eq_true_iff, decide_eq_true_eq, ne_eq,
                sumSubVal_eq_zero_iff]
              constructor
              · rintro ⟨j, hj⟩ hall
                have hne : subVal μs₁.reduceOption (i, j) ≠ 0 := by
                  have := (hpref_val (i, j)).2; rw [hj] at this; exact of_decide_eq_true this
                exact hne (hall j)
              · intro hsum_ne
                by_contra hall; push Not at hall
                apply hsum_ne
                intro j
                have := (hpref_val (i, j)).2
                have hf : (ph (i, j)).isPos = false := Bool.eq_false_iff.mpr (hall j)
                rw [hf] at this
                simpa using this
            -- Walk through the `k` emit transitions from `idx = 0` to `idx = k` and the exit to
            -- `.sim`.
            have hemit_walk : ∀ (rem : ℕ) (idx : Fin (k + 1))
                (μs_pre μs_suf : List (Option (α ⊕ (SubIdx k l × Bool))))
                (dr_cur : Fin k → CounterDir × Fin (l + 1)) (ph_cur : SubIdx k l → SubPhase),
                k - idx.1 = rem →
                enfa.MTr (.sim M.start initDr initPh) μs_pre (.emit nextQ ops idx dr_cur ph_cur) →
                enfa.MTr (.emit nextQ ops idx dr_cur ph_cur) μs_suf (.drain phEnd) →
                (∀ u, parikh (μs_pre.reduceOption ++ μs_suf.reduceOption) (Sum.inr (u, false)) =
                      parikh (μs_pre.reduceOption ++ μs_suf.reduceOption) (Sum.inr (u, true))) →
                ∃ (μs_mid μs_rest : List (Option (α ⊕ (SubIdx k l × Bool))))
                  (dr_f : Fin k → CounterDir × Fin (l + 1)) (ph_f : SubIdx k l → SubPhase),
                  μs_suf = μs_mid ++ μs_rest ∧
                  enfa.MTr (.sim M.start initDr initPh) (μs_pre ++ μs_mid)
                    (.sim nextQ dr_f ph_f) ∧
                  enfa.MTr (.sim nextQ dr_f ph_f) μs_rest (.drain phEnd) ∧
                  eraseRightHom α (SubIdx k l × Bool) μs_mid.reduceOption = [] ∧
                  (∀ i : Fin k, i.1 < idx.1 →
                    sumSubVal (μs_pre ++ μs_mid).reduceOption i = sumSubVal μs_pre.reduceOption i ∧
                    dr_f i = dr_cur i) ∧
                  (∀ i : Fin k, idx.1 ≤ i.1 →
                    (ops i).apply (sumSubVal μs_pre.reduceOption i)
                      (sumSubVal (μs_pre ++ μs_mid).reduceOption i) ∧
                    ((dr_f i).1, (dr_f i).2.1) =
                      (ops i).nextDirRev (dr_cur i).1 (dr_cur i).2.1) := by
              intro rem
              induction rem with
              | zero =>
                intro idx μs_pre μs_suf dr_cur ph_cur hrem hpre hsuf hbal_e
                have hidxk : idx.1 = k := by omega
                cases μs_suf with
                | nil => cases hsuf.nil_eq
                | cons l' μs_r =>
                  rcases LTS.MTr.cons_iff.mp hsuf with ⟨sm, htr', hr'⟩
                  cases sm with
                  | drain _ => simp [enfa, ncmTraceTr] at htr'
                  | emit _ _ _ _ _ =>
                    simp only [enfa, ncmTraceTr] at htr'
                    rcases htr' with ⟨_, _, hlt, _⟩; omega
                  | sim q' dr' ph' =>
                    simp only [enfa, ncmTraceTr] at htr'
                    rcases htr' with ⟨hidx_e, hl', hq', hdr', hph'⟩
                    subst l' q' dr' ph'
                    have htr_exit : enfa.Tr (.emit nextQ ops idx dr_cur ph_cur) none
                        (.sim nextQ dr_cur ph_cur) := ⟨hidx_e, rfl, rfl, rfl, rfl⟩
                    refine ⟨[none], μs_r, dr_cur, ph_cur, rfl,
                      LTS.MTr.comp enfa.toLTS hpre
                        (LTS.MTr.cons_iff.mpr ⟨_, htr_exit, (LTS.MTr.nil_iff _ _ _).mpr rfl⟩),
                      hr', by simp, fun i _ => by simp [List.reduceOption_append],
                      fun i hi => by omega⟩
              | succ rem ih_r =>
                intro idx μs_pre μs_suf dr_cur ph_cur hrem hpre hsuf hbal_e
                have hlt : idx.1 < k := by omega
                cases μs_suf with
                | nil => cases hsuf.nil_eq
                | cons l' μs_r =>
                  rcases LTS.MTr.cons_iff.mp hsuf with ⟨sm, htr', hr'⟩
                  cases sm with
                  | drain _ => simp [enfa, ncmTraceTr] at htr'
                  | sim _ _ _ =>
                    simp only [enfa, ncmTraceTr] at htr'; omega
                  | emit nq' ops' idx' dr' ph' =>
                    simp only [enfa, ncmTraceTr] at htr'
                    rcases htr' with ⟨hnq', hops', _, hidx', out, rfl, hle_r, hdr', hop_step⟩
                    subst nq' ops'
                    have htr_emit : enfa.Tr (.emit nextQ ops idx dr_cur ph_cur) (out.map Sum.inr)
                        (.emit nextQ ops idx' dr' ph') :=
                      ⟨rfl, rfl, hlt, hidx', out, rfl, hle_r, hdr', hop_step⟩
                    have hpre' : enfa.MTr (.sim M.start initDr initPh)
                        (μs_pre ++ [out.map Sum.inr]) (.emit nextQ ops idx' dr' ph') :=
                      LTS.MTr.comp enfa.toLTS hpre
                        (LTS.MTr.cons_iff.mpr ⟨_, htr_emit, (LTS.MTr.nil_iff _ _ _).mpr rfl⟩)
                    have hred_shift :
                        (μs_pre ++ [out.map Sum.inr]).reduceOption ++ μs_r.reduceOption =
                        μs_pre.reduceOption ++ ((out.map Sum.inr) :: μs_r).reduceOption := by
                      cases out <;> simp [List.reduceOption_append, List.append_assoc]
                    obtain ⟨μs_mid, μs_rest, dr_f, ph_f, hr_eq, hpre_f, hrest_f, her_mid,
                      hkeep, hupd⟩ := ih_r idx' (μs_pre ++ [out.map Sum.inr]) μs_r dr' ph'
                      (by omega) hpre' hr' (fun u => by rw [hred_shift]; exact hbal_e u)
                    refine ⟨out.map Sum.inr :: μs_mid, μs_rest, dr_f, ph_f,
                      by rw [hr_eq]; rfl, by simpa [List.append_assoc] using hpre_f, hrest_f, ?_,
                      ?_, ?_⟩
                    · cases out with
                      | none => simpa using her_mid
                      | some o =>
                        simp only [Option.map_some, List.reduceOption_cons_of_some]
                        rw [Language.Hom.map_cons, eraseRightHom_inr, List.nil_append, her_mid]
                    · intro i hi
                      have hne : i ≠ ⟨idx.1, hlt⟩ := fun h => by
                        have := congrArg Fin.val h; simp at this; omega
                      have hi' : i.1 < idx'.1 := by omega
                      obtain ⟨hv, hd⟩ := hkeep i hi'
                      have hstep_val : sumSubVal (μs_pre ++ [out.map Sum.inr]).reduceOption i =
                          sumSubVal μs_pre.reduceOption i := by
                        cases hop : ops ⟨idx.1, hlt⟩ <;> simp only [hop] at hop_step
                        · rcases hop_step with ⟨rfl, _⟩; simp [List.reduceOption_append]
                        · rcases hop_step with ⟨hlt', _, rfl, _⟩
                          rw [List.reduceOption_append]
                          simp only [Option.map_some, List.reduceOption_cons_of_some,
                            List.reduceOption_nil]
                          have hval_u := (phaseCompat_prefix_value
                            (mtr_phaseCompat M enfa rfl hpre (⟨idx.1, hlt⟩, ⟨_, hlt'⟩))
                            (mtr_phaseCompat M enfa rfl hsuf (⟨idx.1, hlt⟩, ⟨_, hlt'⟩))
                            (hend _) (hbal_e _)).1
                          rw [sumSubVal_append_inc _ _ _ hval_u]
                          simp [hne]
                        · rcases hop_step with ⟨j, hph_u, rfl, _⟩
                          rw [List.reduceOption_append]
                          simp only [Option.map_some, List.reduceOption_cons_of_some,
                            List.reduceOption_nil]
                          have hval_u := phaseCompat_prefix_value
                            (mtr_phaseCompat M enfa rfl hpre (⟨idx.1, hlt⟩, j))
                            (mtr_phaseCompat M enfa rfl hsuf (⟨idx.1, hlt⟩, j))
                            (hend _) (hbal_e _)
                          have hpos_u : (ph_cur (⟨idx.1, hlt⟩, j)).isPos = true := by
                            rcases hph_u with h1 | h1 <;> simp [h1]
                          have hne0 : subVal μs_pre.reduceOption (⟨idx.1, hlt⟩, j) ≠ 0 :=
                            of_decide_eq_true (hval_u.2.trans hpos_u)
                          have hlt_u : parikh μs_pre.reduceOption (Sum.inr ((⟨idx.1, hlt⟩, j),
                            true)) <
                              parikh μs_pre.reduceOption (Sum.inr ((⟨idx.1, hlt⟩, j), false)) :=
                            parikh_true_lt_false_of_subVal_ne_zero hne0
                          have hdec := sumSubVal_append_dec μs_pre.reduceOption (⟨idx.1, hlt⟩,
                            j) i hlt_u
                          simpa [hne] using hdec
                      refine ⟨?_, ?_⟩
                      · simpa [List.append_assoc, hstep_val] using hv
                      · rw [hd, hdr', Function.update_of_ne hne]
                    · intro i hi
                      by_cases heq_i : i.1 = idx.1
                      · have hi_eq : i = ⟨idx.1, hlt⟩ := Fin.ext heq_i
                        subst hi_eq
                        obtain ⟨hv, hd⟩ := hkeep ⟨idx.1, hlt⟩ (by omega)
                        have hdr_eq : dr_f ⟨idx.1, hlt⟩ =
                            ((ops ⟨idx.1, hlt⟩).nextDirRev (dr_cur ⟨idx.1, hlt⟩).1
                              (dr_cur ⟨idx.1, hlt⟩).2.1 |>.1,
                             ⟨((ops ⟨idx.1, hlt⟩).nextDirRev (dr_cur ⟨idx.1, hlt⟩).1
                              (dr_cur ⟨idx.1, hlt⟩).2.1).2, Nat.lt_succ_of_le hle_r⟩) := by
                          rw [hd, hdr', Function.update_self]
                        refine ⟨?_, by simp [hdr_eq]⟩
                        have hsum_eq :
                            sumSubVal (μs_pre ++ (out.map Sum.inr :: μs_mid)).reduceOption
                            ⟨idx.1, hlt⟩ =
                            sumSubVal (μs_pre ++ [out.map Sum.inr]).reduceOption ⟨idx.1, hlt⟩ := by
                          simpa [List.append_assoc] using hv
                        rw [hsum_eq]
                        cases hop : ops ⟨idx.1, hlt⟩ <;> simp only [hop] at hop_step ⊢
                        · rcases hop_step with ⟨rfl, _⟩; simp [List.reduceOption_append]
                        · rcases hop_step with ⟨hlt', _, rfl, _⟩
                          rw [List.reduceOption_append]
                          simp only [Option.map_some, List.reduceOption_cons_of_some,
                            List.reduceOption_nil, CounterOp.apply_inc]
                          have hval_u := (phaseCompat_prefix_value
                            (mtr_phaseCompat M enfa rfl hpre (⟨idx.1, hlt⟩, ⟨_, hlt'⟩))
                            (mtr_phaseCompat M enfa rfl hsuf (⟨idx.1, hlt⟩, ⟨_, hlt'⟩))
                            (hend _) (hbal_e _)).1
                          rw [sumSubVal_append_inc _ _ _ hval_u]
                          simp
                        · rcases hop_step with ⟨j, hph_u, rfl, _⟩
                          rw [List.reduceOption_append]
                          simp only [Option.map_some, List.reduceOption_cons_of_some,
                            List.reduceOption_nil, CounterOp.apply_dec]
                          have hval_u := phaseCompat_prefix_value
                            (mtr_phaseCompat M enfa rfl hpre (⟨idx.1, hlt⟩, j))
                            (mtr_phaseCompat M enfa rfl hsuf (⟨idx.1, hlt⟩, j))
                            (hend _) (hbal_e _)
                          have hpos_u : (ph_cur (⟨idx.1, hlt⟩, j)).isPos = true := by
                            rcases hph_u with h1 | h1 <;> simp [h1]
                          have hne0 : subVal μs_pre.reduceOption (⟨idx.1, hlt⟩, j) ≠ 0 :=
                            of_decide_eq_true (hval_u.2.trans hpos_u)
                          have hlt_u : parikh μs_pre.reduceOption (Sum.inr ((⟨idx.1, hlt⟩, j),
                            true)) <
                              parikh μs_pre.reduceOption (Sum.inr ((⟨idx.1, hlt⟩, j), false)) :=
                            parikh_true_lt_false_of_subVal_ne_zero hne0
                          have hdec := sumSubVal_append_dec μs_pre.reduceOption (⟨idx.1, hlt⟩, j)
                            ⟨idx.1, hlt⟩ hlt_u
                          simpa using hdec.symm
                      · have hi' : idx'.1 ≤ i.1 := by omega
                        have hne : i ≠ ⟨idx.1, hlt⟩ := fun h => heq_i (congrArg Fin.val h)
                        obtain ⟨happ, hdr_i⟩ := hupd i hi'
                        have hstep_val : sumSubVal (μs_pre ++ [out.map Sum.inr]).reduceOption i =
                            sumSubVal μs_pre.reduceOption i := by
                          cases hop : ops ⟨idx.1, hlt⟩ <;> simp only [hop] at hop_step
                          · rcases hop_step with ⟨rfl, _⟩; simp [List.reduceOption_append]
                          · rcases hop_step with ⟨hlt', _, rfl, _⟩
                            rw [List.reduceOption_append]
                            simp only [Option.map_some, List.reduceOption_cons_of_some,
                              List.reduceOption_nil]
                            have hval_u := (phaseCompat_prefix_value
                              (mtr_phaseCompat M enfa rfl hpre (⟨idx.1, hlt⟩, ⟨_, hlt'⟩))
                              (mtr_phaseCompat M enfa rfl hsuf (⟨idx.1, hlt⟩, ⟨_, hlt'⟩))
                              (hend _) (hbal_e _)).1
                            rw [sumSubVal_append_inc _ _ _ hval_u]
                            simp [hne]
                          · rcases hop_step with ⟨j, hph_u, rfl, _⟩
                            rw [List.reduceOption_append]
                            simp only [Option.map_some, List.reduceOption_cons_of_some,
                              List.reduceOption_nil]
                            have hval_u := phaseCompat_prefix_value
                              (mtr_phaseCompat M enfa rfl hpre (⟨idx.1, hlt⟩, j))
                              (mtr_phaseCompat M enfa rfl hsuf (⟨idx.1, hlt⟩, j))
                              (hend _) (hbal_e _)
                            have hpos_u : (ph_cur (⟨idx.1, hlt⟩, j)).isPos = true := by
                              rcases hph_u with h1 | h1 <;> simp [h1]
                            have hne0 : subVal μs_pre.reduceOption (⟨idx.1, hlt⟩, j) ≠ 0 :=
                              of_decide_eq_true (hval_u.2.trans hpos_u)
                            have hlt_u : parikh μs_pre.reduceOption (Sum.inr ((⟨idx.1, hlt⟩, j),
                              true)) <
                                parikh μs_pre.reduceOption (Sum.inr ((⟨idx.1, hlt⟩, j),
                                  false)) :=
                              parikh_true_lt_false_of_subVal_ne_zero hne0
                            have hdec := sumSubVal_append_dec μs_pre.reduceOption (⟨idx.1, hlt⟩,
                              j) i hlt_u
                            simpa [hne] using hdec
                        rw [hstep_val] at happ
                        rw [hdr', Function.update_of_ne hne] at hdr_i
                        exact ⟨by simpa [List.append_assoc] using happ, hdr_i⟩
            -- Apply `hemit_walk` starting from `μs₁ ++ [inp.map Sum.inl]`.
            have hm_pre1 : enfa.MTr (.sim M.start initDr initPh)
                (μs₁ ++ [inp.map Sum.inl]) (.emit nextQ ops ⟨0, Nat.zero_lt_succ k⟩ dr ph) := by
              have htr1 : enfa.Tr (.sim q dr ph) (inp.map Sum.inl)
                  (.emit nextQ ops ⟨0, Nat.zero_lt_succ k⟩ dr ph) :=
                ⟨rfl, rfl, rfl, inp, rfl, hMtr⟩
              exact LTS.MTr.comp enfa.toLTS hm₁
                (LTS.MTr.cons_iff.mpr ⟨_, htr1, (LTS.MTr.nil_iff _ _ _).mpr rfl⟩)
            have hred_shift1 :
                (μs₁ ++ [inp.map Sum.inl]).reduceOption ++ μs₂'.reduceOption =
                μs₁.reduceOption ++ ((inp.map Sum.inl) :: μs₂').reduceOption := by
              cases inp <;> simp [List.reduceOption_append, List.append_assoc]
            obtain ⟨μs_mid, μs_rest, dr_f, ph_f, hμs₂_eq, hpre_f, hrest_f, her_mid, _, hupd⟩ :=
              hemit_walk k ⟨0, Nat.zero_lt_succ k⟩ (μs₁ ++ [inp.map Sum.inl]) μs₂' dr ph
                (Nat.sub_zero k) hm_pre1 hm₂' (fun u => by rw [hred_shift1]; exact hbal' u)
            have hlt_len : μs_rest.length < n := by
              have hlen2 : μs₂'.length = μs_mid.length + μs_rest.length := by
                rw [hμs₂_eq, List.length_append]
              simp only [List.length_cons] at hlen
              omega
            have hbal_rest : ∀ u,
                parikh ((μs₁ ++ [inp.map Sum.inl] ++ μs_mid).reduceOption ++ μs_rest.reduceOption)
                  (Sum.inr (u, false)) =
                parikh ((μs₁ ++ [inp.map Sum.inl] ++ μs_mid).reduceOption ++ μs_rest.reduceOption)
                  (Sum.inr (u, true)) := by
              intro u
              have h1 : (μs₁ ++ [inp.map Sum.inl] ++ μs_mid).reduceOption ++ μs_rest.reduceOption =
                  μs₁.reduceOption ++ ((inp.map Sum.inl) :: μs₂').reduceOption := by
                rw [hμs₂_eq, List.reduceOption_append, List.reduceOption_append, List.append_assoc,
                  ← List.reduceOption_append]
                cases inp <;> simp [List.reduceOption_append, List.append_assoc]
              rw [h1]; exact hbal' u
            obtain ⟨cEnd, hsteps_rest, hacc_end⟩ :=
              ih μs_rest.length hlt_len μs_rest rfl
                (μs₁ ++ [inp.map Sum.inl] ++ μs_mid) nextQ dr_f ph_f hpre_f hrest_f hbal_rest
            have hval_inp : ∀ i : Fin k,
                sumSubVal (μs₁ ++ [inp.map Sum.inl]).reduceOption i = sumSubVal μs₁.reduceOption i
                := by
              intro i
              cases inp with
              | none => simp [List.reduceOption_append]
              | some a =>
                rw [List.reduceOption_append]
                simpa using sumSubVal_append_inl μs₁.reduceOption a i
            have hstepM : M.Step
                ⟨q, sumSubVal μs₁.reduceOption, fun i => (dr i).1, fun i => (dr i).2.1⟩ inp
                ⟨nextQ, sumSubVal (μs₁ ++ [inp.map Sum.inl] ++ μs_mid).reduceOption,
                  fun i => (dr_f i).1, fun i => (dr_f i).2.1⟩ := by
              refine ⟨ops, hz_eq ▸ hMtr, fun i => ?_⟩
              obtain ⟨happ, hdr_i⟩ := hupd i (Nat.zero_le _)
              rw [hval_inp i] at happ
              exact ⟨happ, hdr_i, Nat.lt_succ_iff.mp (dr_f i).2.2⟩
            have her_full :
                eraseRightHom α (SubIdx k l × Bool) ((inp.map Sum.inl) :: μs₂').reduceOption =
                inp.toList ++ eraseRightHom α (SubIdx k l × Bool) μs_rest.reduceOption := by
              rw [hμs₂_eq]
              cases inp with
              | none =>
                simp only [Option.map_none, List.reduceOption_cons_of_none,
                  List.reduceOption_append, Language.Hom.map_append, her_mid, List.nil_append,
                  Option.toList_none]
              | some a =>
                simp only [Option.map_some, List.reduceOption_cons_of_some,
                  List.reduceOption_append, Option.toList_some]
                rw [Language.Hom.map_cons, eraseRightHom_inl, Language.Hom.map_append, her_mid,
                  List.nil_append]
            rw [her_full]
            exact ⟨cEnd, .step hstepM hsteps_rest, hacc_end⟩
    obtain ⟨cEnd, hst, hacc⟩ := hsim μs [] M.start initDr initPh
      ((LTS.MTr.nil_iff _ _ _).mpr rfl) hm_full (by simpa using hbal)
    have hinit : (⟨M.start, sumSubVal ([] : List (α ⊕ (SubIdx k l × Bool))),
        fun i => (initDr i).1, fun i => (initDr i).2.1⟩ : NCMConfig Q k) = M.initConfig := by
      ext i <;> simp [sumSubVal_nil, initDr]
    exact NCM.mem_language_iff.mpr ⟨cEnd, hinit ▸ hst, hacc⟩
  -- Step 2: Completeness of `enfa`.
  have hcomp : ∀ (w : List α), w ∈ M.language →
      ∃ μs : List (Option (α ⊕ (SubIdx k l × Bool))),
        (∃ phEnd, (∀ u, (phEnd u).isZero = true) ∧
          enfa.MTr (.sim M.start initDr initPh) μs (.drain phEnd)) ∧
        eraseRightHom α (SubIdx k l × Bool) μs.reduceOption = w ∧
        ∀ u, parikh μs.reduceOption (Sum.inr (u, false)) =
             parikh μs.reduceOption (Sum.inr (u, true)) := by
    intro w hw
    rcases NCM.mem_language_iff.mp hw with ⟨cEnd, hsteps, hacc⟩
    -- Simulation invariant maintained at every `.sim` point along `hsteps`.
    let Inv (c : NCMConfig Q k) (dr : Fin k → CounterDir × Fin (l + 1))
        (ph : SubIdx k l → SubPhase) (sub : SubIdx k l → ℕ)
        (μs : List (Option (α ⊕ (SubIdx k l × Bool)))) : Prop :=
      (∀ i, c.dir i = (dr i).1 ∧ c.rev i = (dr i).2.1) ∧
      (∀ i, CounterDirInv (c.cnt i) (c.dir i) (c.rev i)) ∧
      (∀ i, c.cnt i = ∑ j : Fin (l / 2 + 1), sub (i, j)) ∧
      (∀ u, decide (sub u ≠ 0) = (ph u).isPos) ∧
      (∀ i j, c.dir i = .init → ph (i, j) = .initZero) ∧
      (∀ i j, c.rev i < 2 * j.1 → ph (i, j) = .initZero) ∧
      (∀ i j, c.rev i = 2 * j.1 → c.dir i = .inc → ph (i, j) = .initZero ∨ ph (i, j) = .incPos) ∧
      (∀ u, parikh μs.reduceOption (Sum.inr (u, false)) =
            parikh μs.reduceOption (Sum.inr (u, true)) + sub u)
    have hwalk : ∀ {c₁ c₂ : NCMConfig Q k} {u : List α}, M.Steps c₁ u c₂ →
        ∀ (dr₁ : Fin k → CounterDir × Fin (l + 1)) (ph₁ : SubIdx k l → SubPhase)
          (sub₁ : SubIdx k l → ℕ) (μs₁ : List (Option (α ⊕ (SubIdx k l × Bool)))),
          enfa.MTr (.sim M.start initDr initPh) μs₁ (.sim c₁.state dr₁ ph₁) →
          Inv c₁ dr₁ ph₁ sub₁ μs₁ →
          ∃ (dr₂ : Fin k → CounterDir × Fin (l + 1)) (ph₂ : SubIdx k l → SubPhase)
            (sub₂ : SubIdx k l → ℕ) (μs₂ : List (Option (α ⊕ (SubIdx k l × Bool)))),
            enfa.MTr (.sim M.start initDr initPh) (μs₁ ++ μs₂) (.sim c₂.state dr₂ ph₂) ∧
            eraseRightHom α (SubIdx k l × Bool) μs₂.reduceOption = u ∧
            Inv c₂ dr₂ ph₂ sub₂ (μs₁ ++ μs₂) := by
      intro c₁ c₂ u hst
      induction hst with
      | refl c =>
        intro dr₁ ph₁ sub₁ μs₁ hm₁ hinv₁
        exact ⟨dr₁, ph₁, sub₁, [], by simpa using hm₁, by simp, by simpa using hinv₁⟩
      | step h1 h2 ih =>
        rename_i c₁ c_m c₂ inp u'
        intro dr₁ ph₁ sub₁ μs₁ hm₁ hinv₁
        rcases h1 with ⟨ops, hMtr, hops⟩
        obtain ⟨hdr₁, hdir₁, hsum₁, hpos₁, hinit_z₁, hlt_zero₁, heq_inc₁, hbal₁⟩ := hinv₁
        have hz₁ : phIsPos ph₁ = fun i => decide (c₁.cnt i ≠ 0) := by
          funext i
          rw [Bool.eq_iff_iff, phIsPos_eq_true_iff, decide_eq_true_eq, hsum₁ i]
          constructor
          · rintro ⟨j, hj⟩
            have hne : sub₁ (i, j) ≠ 0 := of_decide_eq_true ((hpos₁ (i, j)).trans hj)
            intro hsum0
            exact hne (Finset.sum_eq_zero_iff.mp hsum0 j (Finset.mem_univ j))
          · intro hne
            by_contra hall; push Not at hall
            apply hne
            refine Finset.sum_eq_zero fun j _ => ?_
            have hf : (ph₁ (i, j)).isPos = false := Bool.eq_false_iff.mpr (hall j)
            simpa [hf] using hpos₁ (i, j)
        -- Step from `.sim` to `.emit 0` reading `inp`.
        have hm_e0 : enfa.MTr (.sim M.start initDr initPh)
            (μs₁ ++ [inp.map Sum.inl])
            (.emit c_m.state ops ⟨0, Nat.zero_lt_succ k⟩ dr₁ ph₁) := by
          have htr0 : enfa.Tr (.sim c₁.state dr₁ ph₁) (inp.map Sum.inl)
              (.emit c_m.state ops ⟨0, Nat.zero_lt_succ k⟩ dr₁ ph₁) :=
            ⟨rfl, rfl, rfl, inp, rfl, hz₁.symm ▸ hMtr⟩
          exact LTS.MTr.comp enfa.toLTS hm₁
            (LTS.MTr.cons_iff.mpr ⟨_, htr0, (LTS.MTr.nil_iff _ _ _).mpr rfl⟩)
        -- Process counters `0, ..., k - 1` one by one in `.emit`.
        have hemit_sim : ∀ (idx : ℕ) (hidx : idx ≤ k),
            ∃ (dr_c : Fin k → CounterDir × Fin (l + 1)) (ph_c : SubIdx k l → SubPhase)
              (sub_c : SubIdx k l → ℕ) (μs_e : List (Option (α ⊕ (SubIdx k l × Bool)))),
              enfa.MTr (.sim M.start initDr initPh) (μs₁ ++ [inp.map Sum.inl] ++ μs_e)
                (.emit c_m.state ops ⟨idx, Nat.lt_succ_of_le hidx⟩ dr_c ph_c) ∧
              eraseRightHom α (SubIdx k l × Bool) μs_e.reduceOption = [] ∧
              (∀ i : Fin k, i.1 < idx →
                c_m.dir i = (dr_c i).1 ∧ c_m.rev i = (dr_c i).2.1 ∧
                c_m.cnt i = ∑ j : Fin (l / 2 + 1), sub_c (i, j) ∧
                (∀ j, c_m.dir i = .init → ph_c (i, j) = .initZero) ∧
                (∀ j, c_m.rev i < 2 * j.1 → ph_c (i, j) = .initZero) ∧
                (∀ j, c_m.rev i = 2 * j.1 → c_m.dir i = .inc →
                  ph_c (i, j) = .initZero ∨ ph_c (i, j) = .incPos)) ∧
              (∀ i : Fin k, idx ≤ i.1 →
                dr_c i = dr₁ i ∧ (∀ j, sub_c (i, j) = sub₁ (i, j) ∧ ph_c (i, j) = ph₁ (i, j))) ∧
              (∀ u, decide (sub_c u ≠ 0) = (ph_c u).isPos) ∧
              (∀ u, parikh (μs₁ ++ [inp.map Sum.inl] ++ μs_e).reduceOption (Sum.inr (u, false)) =
                    parikh (μs₁ ++ [inp.map Sum.inl] ++ μs_e).reduceOption (Sum.inr (u, true)) +
                      sub_c u) := by
          intro idx
          induction idx with
          | zero =>
            intro _
            refine ⟨dr₁, ph₁, sub₁, [], by simpa using hm_e0, by simp, fun i hi => by omega,
              fun _ _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, hpos₁, fun u => ?_⟩
            cases inp with
            | none => simpa [List.reduceOption_append] using hbal₁ u
            | some a =>
              have h1 : (Sum.inr (u, false) : α ⊕ (SubIdx k l × Bool)) ≠ Sum.inl a := by
                intro h; cases h
              have h2 : (Sum.inr (u, true) : α ⊕ (SubIdx k l × Bool)) ≠ Sum.inl a := by
                intro h; cases h
              simp only [Option.map_some, List.append_nil, List.reduceOption_append,
                List.reduceOption_cons_of_some, List.reduceOption_nil, parikh_append,
                Pi.add_apply, parikh_singleton_ne h1, parikh_singleton_ne h2, add_zero]
              exact hbal₁ u
          | succ m ihm =>
            intro hle_m
            have hm_lt : m < k := by omega
            obtain ⟨dr_c, ph_c, sub_c, μs_e, hm_c, her_e, hdone, htodo, hpos_c, hbal_c⟩ :=
              ihm (Nat.le_of_succ_le hle_m)
            let i₀ : Fin k := ⟨m, hm_lt⟩
            obtain ⟨hdr_i₀, hsubph_i₀⟩ := htodo i₀ (le_refl m)
            obtain ⟨happ_i₀, hdr_step, hrev_le⟩ := hops i₀
            have hinv_m : CounterDirInv (c_m.cnt i₀) (c_m.dir i₀) (c_m.rev i₀) :=
              counterDirInv_step (hdir₁ i₀) happ_i₀ hdr_step
            have hnr_eq : (ops i₀).nextDirRev (dr_c i₀).1 (dr_c i₀).2.1 =
                (c_m.dir i₀, c_m.rev i₀) := by
              rw [hdr_i₀, ← (hdr₁ i₀).1, ← (hdr₁ i₀).2, ← hdr_step]
            let dr_n := Function.update dr_c i₀ (c_m.dir i₀, ⟨c_m.rev i₀,
              Nat.lt_succ_of_le hrev_le⟩)
            cases hop : ops i₀
            · -- `.stay`
              have hcnt_eq : c_m.cnt i₀ = c₁.cnt i₀ := by simpa [hop] using happ_i₀
              have hdir_eq : c_m.dir i₀ = c₁.dir i₀ ∧ c_m.rev i₀ = c₁.rev i₀ := by
                simpa [hop] using hdr_step
              have htr_step : enfa.Tr
                  (.emit c_m.state ops ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hle_m)⟩ dr_c ph_c)
                  none (.emit c_m.state ops ⟨m + 1, Nat.lt_succ_of_le hle_m⟩ dr_n ph_c) := by
                dsimp only [enfa, ncmTraceTr]
                refine ⟨rfl, rfl, hm_lt, rfl, none, rfl, ?_⟩
                change EmitStep i₀ (ops i₀) dr_c ph_c none dr_n ph_c
                rw [hop]
                have hnr' : CounterOp.stay.nextDirRev (dr_c i₀).1 (dr_c i₀).2.1 =
                    (c_m.dir i₀, c_m.rev i₀) := by rw [← hop, hnr_eq]
                refine emitStep_stay (by rw [hnr']; exact hrev_le) ?_
                dsimp only [dr_n]
                congr 1
                exact Prod.ext (congrArg Prod.fst hnr').symm
                  (Fin.ext (congrArg Prod.snd hnr').symm)
              have hm_next : enfa.MTr (.sim M.start initDr initPh)
                  (μs₁ ++ [inp.map Sum.inl] ++ (μs_e ++ [none]))
                  (.emit c_m.state ops ⟨m + 1, Nat.lt_succ_of_le hle_m⟩ dr_n ph_c) := by
                rw [← List.append_assoc]
                exact LTS.MTr.comp enfa.toLTS hm_c
                  (LTS.MTr.cons_iff.mpr ⟨_, htr_step, (LTS.MTr.nil_iff _ _ _).mpr rfl⟩)
              refine ⟨dr_n, ph_c, sub_c, μs_e ++ [none], hm_next,
                by simpa [List.reduceOption_append] using her_e, ?_, ?_, hpos_c, ?_⟩
              · intro i hi
                by_cases him : i.1 < m
                · have hne : i ≠ i₀ := fun h => Nat.ne_of_lt him (congrArg Fin.val h)
                  simpa [dr_n, Function.update_of_ne hne] using hdone i him
                · have heq_i : i = i₀ := Fin.ext (by dsimp only [i₀]; omega)
                  subst i
                  refine ⟨by simp [dr_n], by simp [dr_n], ?_, ?_, ?_, ?_⟩
                  · rw [hcnt_eq, hsum₁ i₀]
                    exact Finset.sum_congr rfl fun j _ => (hsubph_i₀ j).1.symm
                  · intro j hdi
                    rw [(hsubph_i₀ j).2]; exact hinit_z₁ i₀ j (hdir_eq.1 ▸ hdi)
                  · intro j hj
                    rw [(hsubph_i₀ j).2]; exact hlt_zero₁ i₀ j (hdir_eq.2 ▸ hj)
                  · intro j hj hd
                    rw [(hsubph_i₀ j).2]; exact heq_inc₁ i₀ j (hdir_eq.2 ▸ hj) (hdir_eq.1 ▸ hd)
              · intro i hi
                have hne : i ≠ i₀ := fun h => by subst h; simp [i₀] at hi
                simpa [dr_n, Function.update_of_ne hne] using htodo i (by omega)
              · intro u
                have hred : (μs₁ ++ [inp.map Sum.inl] ++ (μs_e ++ [none])).reduceOption =
                    (μs₁ ++ [inp.map Sum.inl] ++ μs_e).reduceOption := by
                  cases inp <;> simp [List.reduceOption_append]
                rw [hred]; exact hbal_c u
            · -- `.inc`
              have hcnt_eq : c_m.cnt i₀ = c₁.cnt i₀ + 1 := by
                simpa [hop] using happ_i₀
              have hdir_inc : c_m.dir i₀ = .inc := by
                cases hc₁d : c₁.dir i₀ <;>
                  simp only [hop, hc₁d, CounterOp.nextDirRev_inc_init,
                    CounterOp.nextDirRev_inc_inc, CounterOp.nextDirRev_inc_dec,
                    Prod.mk.injEq] at hdr_step <;>
                  exact hdr_step.1
              have heven_r : Even (c_m.rev i₀) :=
                (counterDirInv_inc _ _).mp (hdir_inc ▸ hinv_m)
              have hlt_j : c_m.rev i₀ / 2 < l / 2 + 1 := by omega
              let j₀ : Fin (l / 2 + 1) := ⟨c_m.rev i₀ / 2, hlt_j⟩
              let u₀ : SubIdx k l := (i₀, j₀)
              have hrev_ge : c₁.rev i₀ ≤ c_m.rev i₀ := by
                have := CounterOp.nextDirRev_snd_ge (ops i₀) (c₁.dir i₀) (c₁.rev i₀)
                rw [← hdr_step] at this; exact this
              have h2j : 2 * j₀.1 = c_m.rev i₀ := by
                rcases heven_r with ⟨t, ht⟩; dsimp only [j₀]; omega
              have hph_u₀ : ph_c u₀ = .initZero ∨ ph_c u₀ = .incPos := by
                rw [(hsubph_i₀ j₀).2]
                by_cases hlt_r : c₁.rev i₀ < c_m.rev i₀
                · exact Or.inl (hlt_zero₁ i₀ j₀ (by omega))
                · cases hc₁d : c₁.dir i₀
                  · exact Or.inl (hinit_z₁ i₀ j₀ hc₁d)
                  · exact heq_inc₁ i₀ j₀ (by omega) hc₁d
                  · simp [hop, hc₁d] at hdr_step; omega
              let ph_n := Function.update ph_c u₀ .incPos
              let sub_n := Function.update sub_c u₀ (sub_c u₀ + 1)
              have htr_step : enfa.Tr
                  (.emit c_m.state ops ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hle_m)⟩ dr_c ph_c)
                  (some (Sum.inr (u₀, false)))
                  (.emit c_m.state ops ⟨m + 1, Nat.lt_succ_of_le hle_m⟩ dr_n ph_n) := by
                dsimp only [enfa, ncmTraceTr]
                refine ⟨rfl, rfl, hm_lt, rfl, some (u₀, false), rfl, ?_⟩
                change EmitStep i₀ (ops i₀) dr_c ph_c (some (u₀, false)) dr_n ph_n
                rw [hop]
                have hnr' : CounterOp.inc.nextDirRev (dr_c i₀).1 (dr_c i₀).2.1 =
                    (c_m.dir i₀, c_m.rev i₀) := by rw [← hop, hnr_eq]
                have hlt_nr :
                    (CounterOp.inc.nextDirRev (dr_c i₀).1 (dr_c i₀).2.1).2 / 2 < l / 2 + 1 := by
                  rw [hnr']; exact hlt_j
                refine emitStep_inc (by rw [hnr']; exact hrev_le) ?_ hlt_nr ?_ hph_u₀ rfl
                · dsimp only [dr_n]
                  congr 1
                  exact Prod.ext (congrArg Prod.fst hnr').symm
                    (Fin.ext (congrArg Prod.snd hnr').symm)
                · ext
                  · rfl
                  · dsimp only [u₀, j₀]; rw [hnr']
              have hm_next : enfa.MTr (.sim M.start initDr initPh)
                  (μs₁ ++ [inp.map Sum.inl] ++ (μs_e ++ [some (Sum.inr (u₀, false))]))
                  (.emit c_m.state ops ⟨m + 1, Nat.lt_succ_of_le hle_m⟩ dr_n ph_n) := by
                rw [← List.append_assoc]
                exact LTS.MTr.comp enfa.toLTS hm_c
                  (LTS.MTr.cons_iff.mpr ⟨_, htr_step, (LTS.MTr.nil_iff _ _ _).mpr rfl⟩)
              refine ⟨dr_n, ph_n, sub_n, μs_e ++ [some (Sum.inr (u₀, false))], hm_next, ?_,
                ?_, ?_, ?_, ?_⟩
              · rw [List.reduceOption_append, Language.Hom.map_append, her_e, List.nil_append]
                simp [eraseRightHom_inr]
              · intro i hi
                by_cases him : i.1 < m
                · have hne : i ≠ i₀ := fun h => Nat.ne_of_lt him (congrArg Fin.val h)
                  have hne_u : ∀ j, (i, j) ≠ u₀ := fun j h => hne (Prod.mk.inj h).1
                  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdone i him
                  refine ⟨by dsimp only [dr_n]; rw [Function.update_of_ne hne]; exact hd1,
                    by dsimp only [dr_n]; rw [Function.update_of_ne hne]; exact hd2,
                    by rw [hd3]; exact Finset.sum_congr rfl fun j _ =>
                      (Function.update_of_ne (hne_u j) _ _).symm,
                    fun j h => by
                      dsimp only [ph_n]; rw [Function.update_of_ne (hne_u j)]; exact hd4 j h,
                    fun j h => by
                      dsimp only [ph_n]; rw [Function.update_of_ne (hne_u j)]; exact hd5 j h,
                    fun j h1 h2 => by
                      dsimp only [ph_n]; rw [Function.update_of_ne (hne_u j)]; exact hd6 j h1 h2⟩
                · have heq_i : i = i₀ := Fin.ext (by dsimp only [i₀]; omega)
                  subst i
                  refine ⟨by simp [dr_n], by simp [dr_n], ?_, ?_, ?_, ?_⟩
                  · rw [hcnt_eq, hsum₁ i₀]
                    have hsum_n : (∑ j : Fin (l / 2 + 1), sub_n (i₀, j)) =
                        (∑ j : Fin (l / 2 + 1), sub_c (i₀, j)) + 1 := by
                      have h1 := Finset.add_sum_erase Finset.univ (fun j => sub_n (i₀, j))
                        (Finset.mem_univ j₀)
                      have h2 := Finset.add_sum_erase Finset.univ (fun j => sub_c (i₀, j))
                        (Finset.mem_univ j₀)
                      have heq_er : ∑ j ∈ Finset.univ.erase j₀, sub_n (i₀, j) =
                          ∑ j ∈ Finset.univ.erase j₀, sub_c (i₀, j) :=
                        Finset.sum_congr rfl fun j hj =>
                          Function.update_of_ne
                            (fun h => Finset.ne_of_mem_erase hj (Prod.mk.inj h).2)
                            _ _
                      have hs0 : sub_n (i₀, j₀) = sub_c (i₀, j₀) + 1 := Function.update_self _ _ _
                      omega
                    rw [hsum_n]
                    congr 1
                    exact Finset.sum_congr rfl fun j _ => (hsubph_i₀ j).1.symm
                  · intro _ h; rw [hdir_inc] at h; cases h
                  · intro j hj
                    have hne_j : j ≠ j₀ := fun h => by subst h; omega
                    have hne_u : (i₀, j) ≠ u₀ := fun h => hne_j (Prod.mk.inj h).2
                    dsimp only [ph_n]
                    rw [Function.update_of_ne hne_u, (hsubph_i₀ j).2]
                    exact hlt_zero₁ i₀ j (by omega)
                  · intro j hj _
                    have heq_j : j = j₀ := Fin.ext (by omega)
                    subst j
                    right; exact Function.update_self _ _ _
              · intro i hi
                have hne : i ≠ i₀ := fun h => by subst h; simp [i₀] at hi
                have hne_u : ∀ j, (i, j) ≠ u₀ := fun j h => hne (Prod.mk.inj h).1
                obtain ⟨hd, hsp⟩ := htodo i (by omega)
                exact ⟨by dsimp only [dr_n]; rw [Function.update_of_ne hne]; exact hd,
                  fun j => ⟨by
                      dsimp only [sub_n]; rw [Function.update_of_ne (hne_u j)]; exact (hsp j).1,
                    by dsimp only [ph_n]; rw [Function.update_of_ne (hne_u j)]; exact (hsp j).2⟩⟩
              · intro u
                by_cases hu : u = u₀
                · subst hu; simp [sub_n, ph_n]
                · simp [sub_n, ph_n, Function.update_of_ne hu, hpos_c u]
              · intro u
                rw [← List.append_assoc, List.reduceOption_append]
                simp only [List.reduceOption_cons_of_some, List.reduceOption_nil,
                  parikh_append, Pi.add_apply, hbal_c u]
                by_cases hu : u = u₀
                · subst hu
                  simp only [sub_n, Function.update_self]
                  have hne : (Sum.inr (u₀, true) : α ⊕ (SubIdx k l × Bool)) ≠
                      Sum.inr (u₀, false) := by
                    intro h; injection h with h; exact Bool.noConfusion (Prod.mk.inj h).2
                  rw [parikh_singleton_self, parikh_singleton_ne hne]; omega
                · have hne1 : (Sum.inr (u, false) : α ⊕ (SubIdx k l × Bool)) ≠
                      Sum.inr (u₀, false) := by
                    intro h; apply hu; injection h with h; exact (Prod.mk.inj h).1
                  have hne2 : (Sum.inr (u, true) : α ⊕ (SubIdx k l × Bool)) ≠
                      Sum.inr (u₀, false) := by
                    intro h; injection h with h; exact Bool.noConfusion (Prod.mk.inj h).2
                  rw [parikh_singleton_ne hne1, parikh_singleton_ne hne2]
                  simp [sub_n, Function.update_of_ne hu]
            · -- `.dec`
              have hcnt_eq : c₁.cnt i₀ = c_m.cnt i₀ + 1 := by
                simpa [hop] using happ_i₀
              have hdir_dec : c_m.dir i₀ = .dec := by
                cases hc₁d : c₁.dir i₀ <;>
                  simp only [hop, hc₁d, CounterOp.nextDirRev_dec_init,
                    CounterOp.nextDirRev_dec_inc, CounterOp.nextDirRev_dec_dec,
                    Prod.mk.injEq] at hdr_step <;>
                  exact hdr_step.1
              have hrev_ge : c₁.rev i₀ ≤ c_m.rev i₀ := by
                have := CounterOp.nextDirRev_snd_ge (ops i₀) (c₁.dir i₀) (c₁.rev i₀)
                rw [← hdr_step] at this; exact this
              have hex_j : ∃ j : Fin (l / 2 + 1), 0 < sub_c (i₀, j) := by
                by_contra hall; push Not at hall
                have h0 : ∑ j : Fin (l / 2 + 1), sub₁ (i₀, j) = 0 :=
                  Finset.sum_eq_zero fun j _ => by
                    rw [← (hsubph_i₀ j).1]; exact Nat.eq_zero_of_le_zero (hall j)
                rw [← hsum₁ i₀] at h0; omega
              rcases hex_j with ⟨j₀, hj₀_pos⟩
              let u₀ : SubIdx k l := (i₀, j₀)
              have hph_u₀ : ph_c u₀ = .incPos ∨ ph_c u₀ = .decPos := by
                have hp : (ph_c u₀).isPos = true := by
                  simpa [u₀, Nat.ne_of_gt hj₀_pos] using (hpos_c u₀).symm
                cases hpu : ph_c u₀ <;> simp [hpu] at hp ⊢
              let p_new : SubPhase := if sub_c u₀ - 1 = 0 then .finalZero else .decPos
              let ph_n := Function.update ph_c u₀ p_new
              let sub_n := Function.update sub_c u₀ (sub_c u₀ - 1)
              have htr_step : enfa.Tr
                  (.emit c_m.state ops ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hle_m)⟩ dr_c ph_c)
                  (some (Sum.inr (u₀, true)))
                  (.emit c_m.state ops ⟨m + 1, Nat.lt_succ_of_le hle_m⟩ dr_n ph_n) := by
                dsimp only [enfa, ncmTraceTr]
                refine ⟨rfl, rfl, hm_lt, rfl, some (u₀, true), rfl, ?_⟩
                change EmitStep i₀ (ops i₀) dr_c ph_c (some ((i₀, j₀), true)) dr_n ph_n
                rw [hop]
                have hnr' : CounterOp.dec.nextDirRev (dr_c i₀).1 (dr_c i₀).2.1 =
                    (c_m.dir i₀, c_m.rev i₀) := by rw [← hop, hnr_eq]
                refine emitStep_dec (by rw [hnr']; exact hrev_le) ?_ hph_u₀ ?_
                · dsimp only [dr_n]
                  congr 1
                  exact Prod.ext (congrArg Prod.fst hnr').symm
                    (Fin.ext (congrArg Prod.snd hnr').symm)
                · dsimp only [ph_n, p_new]
                  split_ifs
                  · exact Or.inr rfl
                  · exact Or.inl rfl
              have hm_next : enfa.MTr (.sim M.start initDr initPh)
                  (μs₁ ++ [inp.map Sum.inl] ++ (μs_e ++ [some (Sum.inr (u₀, true))]))
                  (.emit c_m.state ops ⟨m + 1, Nat.lt_succ_of_le hle_m⟩ dr_n ph_n) := by
                rw [← List.append_assoc]
                exact LTS.MTr.comp enfa.toLTS hm_c
                  (LTS.MTr.cons_iff.mpr ⟨_, htr_step, (LTS.MTr.nil_iff _ _ _).mpr rfl⟩)
              refine ⟨dr_n, ph_n, sub_n, μs_e ++ [some (Sum.inr (u₀, true))], hm_next, ?_,
                ?_, ?_, ?_, ?_⟩
              · rw [List.reduceOption_append, Language.Hom.map_append, her_e, List.nil_append]
                simp [eraseRightHom_inr]
              · intro i hi
                by_cases him : i.1 < m
                · have hne : i ≠ i₀ := fun h => Nat.ne_of_lt him (congrArg Fin.val h)
                  have hne_u : ∀ j, (i, j) ≠ u₀ := fun j h => hne (Prod.mk.inj h).1
                  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdone i him
                  refine ⟨by dsimp only [dr_n]; rw [Function.update_of_ne hne]; exact hd1,
                    by dsimp only [dr_n]; rw [Function.update_of_ne hne]; exact hd2,
                    by rw [hd3]; exact Finset.sum_congr rfl fun j _ =>
                      (Function.update_of_ne (hne_u j) _ _).symm,
                    fun j h => by
                      dsimp only [ph_n]; rw [Function.update_of_ne (hne_u j)]; exact hd4 j h,
                    fun j h => by
                      dsimp only [ph_n]; rw [Function.update_of_ne (hne_u j)]; exact hd5 j h,
                    fun j h1 h2 => by
                      dsimp only [ph_n]; rw [Function.update_of_ne (hne_u j)]; exact hd6 j h1 h2⟩
                · have heq_i : i = i₀ := Fin.ext (by dsimp only [i₀]; omega)
                  subst i
                  refine ⟨by simp [dr_n], by simp [dr_n], ?_, ?_, ?_, ?_⟩
                  · have hsum_c : (∑ j : Fin (l / 2 + 1), sub_c (i₀, j)) = c₁.cnt i₀ := by
                      rw [hsum₁ i₀]; exact Finset.sum_congr rfl fun j _ => (hsubph_i₀ j).1
                    have hsum_n : (∑ j : Fin (l / 2 + 1), sub_n (i₀, j)) + 1 =
                        ∑ j : Fin (l / 2 + 1), sub_c (i₀, j) := by
                      have h1 := Finset.add_sum_erase Finset.univ (fun j => sub_n (i₀, j))
                        (Finset.mem_univ j₀)
                      have h2 := Finset.add_sum_erase Finset.univ (fun j => sub_c (i₀, j))
                        (Finset.mem_univ j₀)
                      have heq_er : ∑ j ∈ Finset.univ.erase j₀, sub_n (i₀, j) =
                          ∑ j ∈ Finset.univ.erase j₀, sub_c (i₀, j) :=
                        Finset.sum_congr rfl fun j hj =>
                          Function.update_of_ne
                            (fun h => Finset.ne_of_mem_erase hj (Prod.mk.inj h).2)
                            _ _
                      have hs0 : sub_n (i₀, j₀) = sub_c (i₀, j₀) - 1 := Function.update_self _ _ _
                      omega
                    omega
                  · intro _ h; rw [hdir_dec] at h; cases h
                  · intro j hj
                    have hne_j : j ≠ j₀ := by
                      intro heq; subst j
                      have h0 : ph₁ (i₀, j₀) = .initZero := hlt_zero₁ i₀ j₀ (by omega)
                      rw [← (hsubph_i₀ j₀).2] at h0
                      rcases hph_u₀ with h1 | h1 <;> rw [h0] at h1 <;> cases h1
                    have hne_u : (i₀, j) ≠ u₀ := fun h => hne_j (Prod.mk.inj h).2
                    dsimp only [ph_n]
                    rw [Function.update_of_ne hne_u, (hsubph_i₀ j).2]
                    exact hlt_zero₁ i₀ j (by omega)
                  · intro _ _ h; rw [hdir_dec] at h; cases h
              · intro i hi
                have hne : i ≠ i₀ := fun h => by subst h; simp [i₀] at hi
                have hne_u : ∀ j, (i, j) ≠ u₀ := fun j h => hne (Prod.mk.inj h).1
                obtain ⟨hd, hsp⟩ := htodo i (by omega)
                exact ⟨by dsimp only [dr_n]; rw [Function.update_of_ne hne]; exact hd,
                  fun j => ⟨by
                      dsimp only [sub_n]; rw [Function.update_of_ne (hne_u j)]; exact (hsp j).1,
                    by dsimp only [ph_n]; rw [Function.update_of_ne (hne_u j)]; exact (hsp j).2⟩⟩
              · intro u
                by_cases hu : u = u₀
                · subst hu
                  simp only [sub_n, ph_n, Function.update_self, p_new]
                  split_ifs with h0 <;> simp [h0]
                · simp [sub_n, ph_n, Function.update_of_ne hu, hpos_c u]
              · intro u
                rw [← List.append_assoc, List.reduceOption_append]
                simp only [List.reduceOption_cons_of_some, List.reduceOption_nil,
                  parikh_append, Pi.add_apply, hbal_c u]
                by_cases hu : u = u₀
                · subst hu
                  simp only [sub_n, Function.update_self]
                  have hu₀_pos : 0 < sub_c u₀ := hj₀_pos
                  have hne : (Sum.inr (u₀, false) : α ⊕ (SubIdx k l × Bool)) ≠
                      Sum.inr (u₀, true) := by
                    intro h; injection h with h; exact Bool.noConfusion (Prod.mk.inj h).2
                  rw [parikh_singleton_ne hne, parikh_singleton_self]; omega
                · have hne1 : (Sum.inr (u, false) : α ⊕ (SubIdx k l × Bool)) ≠
                      Sum.inr (u₀, true) := by
                    intro h; injection h with h; exact Bool.noConfusion (Prod.mk.inj h).2
                  have hne2 : (Sum.inr (u, true) : α ⊕ (SubIdx k l × Bool)) ≠
                      Sum.inr (u₀, true) := by
                    intro h; apply hu; injection h with h; exact (Prod.mk.inj h).1
                  rw [parikh_singleton_ne hne1, parikh_singleton_ne hne2]
                  simp [sub_n, Function.update_of_ne hu]
        -- Finish the `.emit k → .sim` transition and invoke `ih`.
        obtain ⟨dr_m, ph_m, sub_m, μs_e, hm_ek, her_e, hdone_m, _, hpos_m, hbal_m⟩ :=
          hemit_sim k le_rfl
        have hm_sim : enfa.MTr (.sim M.start initDr initPh)
            (μs₁ ++ ([inp.map Sum.inl] ++ μs_e ++ [none])) (.sim c_m.state dr_m ph_m) := by
          have htr_back : enfa.Tr (.emit c_m.state ops ⟨k, Nat.lt_succ_self k⟩ dr_m ph_m)
              none (.sim c_m.state dr_m ph_m) := by
            simp [enfa, ncmTraceTr]
          rw [show μs₁ ++ ([inp.map Sum.inl] ++ μs_e ++ [none]) =
              (μs₁ ++ [inp.map Sum.inl] ++ μs_e) ++ [none] by simp [List.append_assoc]]
          exact LTS.MTr.comp enfa.toLTS hm_ek
            (LTS.MTr.cons_iff.mpr ⟨_, htr_back, (LTS.MTr.nil_iff _ _ _).mpr rfl⟩)
        have hinv_m : Inv c_m dr_m ph_m sub_m (μs₁ ++ ([inp.map Sum.inl] ++ μs_e ++ [none])) := by
          refine ⟨fun i => ⟨(hdone_m i i.2).1, (hdone_m i i.2).2.1⟩,
            fun i => counterDirInv_step (hdir₁ i) (hops i).1 (hops i).2.1,
            fun i => (hdone_m i i.2).2.2.1, hpos_m,
            fun i j h => (hdone_m i i.2).2.2.2.1 j h,
            fun i j h => (hdone_m i i.2).2.2.2.2.1 j h,
            fun i j h1 h2 => (hdone_m i i.2).2.2.2.2.2 j h1 h2, fun u => ?_⟩
          have hred : (μs₁ ++ ([inp.map Sum.inl] ++ μs_e ++ [none])).reduceOption =
              (μs₁ ++ [inp.map Sum.inl] ++ μs_e).reduceOption := by
            cases inp <;> simp [List.reduceOption_append]
          rw [hred]; exact hbal_m u
        obtain ⟨dr₂, ph₂, sub₂, μs₂, hm₂, her₂, hinv₂⟩ :=
          ih dr_m ph_m sub_m (μs₁ ++ ([inp.map Sum.inl] ++ μs_e ++ [none])) hm_sim hinv_m
        refine ⟨dr₂, ph₂, sub₂, ([inp.map Sum.inl] ++ μs_e ++ [none]) ++ μs₂,
          by simpa [List.append_assoc] using hm₂, ?_, by simpa [List.append_assoc] using hinv₂⟩
        rw [List.reduceOption_append, List.reduceOption_append, List.reduceOption_append,
          Language.Hom.map_append, Language.Hom.map_append, Language.Hom.map_append, her_e, her₂]
        cases inp with
        | none => simp
        | some a => simp [eraseRightHom_inl]
    have hinv0 : Inv M.initConfig initDr initPh 0 [] :=
      ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => by simp,
        fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ h => by simp at h,
        fun _ => by simp⟩
    obtain ⟨dr₂, ph₂, sub₂, μs_w, hm_w, her_w, hinv₂⟩ :=
      hwalk hsteps initDr initPh 0 [] ((LTS.MTr.nil_iff _ _ _).mpr rfl) hinv0
    simp only [List.nil_append] at hm_w hinv₂
    obtain ⟨_, _, _, hpos₂, _, _, _, hbal₂⟩ := hinv₂
    obtain ⟨phEnd, μs_d, hm_d, hend, her_d, hc0_d, hd_d⟩ :=
      exists_drain_run M enfa rfl sub₂ ph₂ hpos₂
    have htr_drain : enfa.Tr (.sim cEnd.state dr₂ ph₂) none (.drain ph₂) := by
      simp [enfa, ncmTraceTr, hacc]
    refine ⟨μs_w ++ (none :: μs_d),
      ⟨phEnd, hend, LTS.MTr.comp enfa.toLTS hm_w (LTS.MTr.cons_iff.mpr ⟨.drain ph₂, htr_drain,
        hm_d⟩)⟩,
      ?_, fun u => ?_⟩
    · rw [List.reduceOption_append, List.reduceOption_cons_of_none, Language.Hom.map_append,
        her_w, her_d, List.append_nil]
    · rw [List.reduceOption_append, List.reduceOption_cons_of_none, parikh_append,
        Pi.add_apply, Pi.add_apply, hc0_d u, hd_d u, add_zero, hbal₂ u]
  -- Step 3: Reindex `SubIdx k l` to `Fin m` via `Fintype.equivFin`.
  let e : SubIdx k l ≃ Fin (Fintype.card (SubIdx k l)) := Fintype.equivFin (SubIdx k l)
  let m := Fintype.card (SubIdx k l)
  let reidx : Language.Hom (α ⊕ (SubIdx k l × Bool)) (α ⊕ (Fin m × Bool)) :=
    Language.Hom.lift fun
      | Sum.inl a => [Sum.inl a]
      | Sum.inr (u, b) => [Sum.inr (e u, b)]
  let R : Language (α ⊕ (Fin m × Bool)) := (Acceptor.language enfa).image reidx
  have hR_reg : R.IsRegular := isRegular_image_hom hR₀_reg reidx
  have hreidx_erase : ∀ w : List (α ⊕ (SubIdx k l × Bool)),
      eraseRightHom α (Fin m × Bool) (reidx w) = eraseRightHom α (SubIdx k l × Bool) w := by
    intro w; induction w with
    | nil => simp
    | cons x w ih =>
      rw [Language.Hom.map_cons reidx, Language.Hom.map_append, ih,
        Language.Hom.map_cons (eraseRightHom α (SubIdx k l × Bool))]
      congr 1
      rcases x with a | ⟨u, b⟩ <;>
        simp [reidx, Language.Hom.lift_eq_flatMap, eraseRightHom_inl, eraseRightHom_inr]
  have hreidx_parikh : ∀ (w : List (α ⊕ (SubIdx k l × Bool))) (u : SubIdx k l) (b : Bool),
      parikh (reidx w) (Sum.inr (e u, b)) = parikh w (Sum.inr (u, b)) := by
    intro w u b
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [Language.Hom.map_cons reidx, parikh_append, Pi.add_apply, ih, parikh_cons, Pi.add_apply]
      congr 1
      rcases x with a | ⟨u', b'⟩
      · simp [reidx, Language.Hom.lift_eq_flatMap, parikh_count]
      · simp only [reidx, Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, parikh_count]
        by_cases h1 : u' = u ∧ b' = b
        · rcases h1 with ⟨rfl, rfl⟩; simp
        · have hne1 : (Sum.inr (e u', b') : α ⊕ (Fin m × Bool)) ≠ Sum.inr (e u, b) := by
            intro h; apply h1; injection h with h
            exact ⟨e.injective (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
          have hne2 : (Sum.inr (u', b') : α ⊕ (SubIdx k l × Bool)) ≠ Sum.inr (u, b) := by
            intro h; apply h1; injection h with h; exact Prod.mk.inj h
          simp [hne1, hne2]
  refine ⟨m, R, hR_reg, ?_⟩
  ext w
  change w ∈ M.language ↔
    ∃ y, (y ∈ R ∧ ∀ j : Fin m, parikh y (Sum.inr (j, false)) = parikh y (Sum.inr (j, true))) ∧
      eraseRightHom α (Fin m × Bool) y = w
  constructor
  · intro hw
    obtain ⟨μs, ⟨phEnd, hend, hm⟩, her, hbal⟩ := hcomp w hw
    have hmem_enfa : μs.reduceOption ∈ Acceptor.language enfa :=
      εNA.FinAcc.mem_language_iff.mpr
        ⟨.sim M.start initDr initPh, rfl, .drain phEnd, ⟨phEnd, rfl, hend⟩, μs, rfl, hm⟩
    refine ⟨reidx μs.reduceOption, ⟨⟨μs.reduceOption, hmem_enfa, rfl⟩, fun j => ?_⟩, ?_⟩
    · rw [← e.apply_symm_apply j, hreidx_parikh, hreidx_parikh, hbal]
    · rw [hreidx_erase, her]
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hbal⟩, rfl⟩
    rw [hreidx_erase]
    rcases εNA.FinAcc.mem_language_iff.mp hx with ⟨s₁, hs₁, s₂, hs₂, μs, rfl, hm⟩
    have hs₁' : s₁ = .sim M.start initDr initPh := hs₁
    rcases hs₂ with ⟨phEnd, rfl, hend⟩
    subst hs₁'
    exact hsound μs phEnd hend hm fun u => by
      simpa [hreidx_parikh] using hbal (e u)

/-- **Ibarra (1978)**: Every reversal-bounded multicounter language is semilinear. -/
theorem isSemilinearFamily_ncmFamily : IsSemilinearFamily ncmFamily := by
  rw [isSemilinearFamily_iff]
  intro α _ L hL
  obtain ⟨m, R, hR, rfl⟩ := ncm_trace_char hL
  have hR_semi : IsSemilinearSet (parikhImage R) :=
    isSemilinear_iff.mp (isSemilinear_of_isRegular hR)
  have hbal_semi : IsSemilinearSet
      { v : α ⊕ (Fin m × Bool) → ℕ |
          ∀ j : Fin m, v (Sum.inr (j, false)) = v (Sum.inr (j, true)) } := by
    have heq : { v : α ⊕ (Fin m × Bool) → ℕ |
          ∀ j : Fin m, v (Sum.inr (j, false)) = v (Sum.inr (j, true)) } =
        ⋂ j ∈ (Finset.univ : Finset (Fin m)),
          { v : α ⊕ (Fin m × Bool) → ℕ |
              v (Sum.inr (j, false)) = v (Sum.inr (j, true)) } := by
      ext v; simp
    rw [heq]
    refine IsSemilinearSet.biInter (Finset.finite_toSet _) fun j _ => ?_
    have := isSemilinearSet_setOfPred_eq
      (M := α ⊕ (Fin m × Bool) → ℕ) (N := ℕ) 0 0
      (Pi.evalAddMonoidHom (fun _ : α ⊕ (Fin m × Bool) => ℕ) (Sum.inr (j, false)))
      (Pi.evalAddMonoidHom (fun _ : α ⊕ (Fin m × Bool) => ℕ) (Sum.inr (j, true)))
    simpa using this
  let L' : Language (α ⊕ (Fin m × Bool)) :=
    { w ∈ R | ∀ j : Fin m, parikh w (Sum.inr (j, false)) = parikh w (Sum.inr (j, true)) }
  have hinter : IsSemilinear L' := by
    refine isSemilinear_iff.mpr ?_
    have hpar : parikhImage L' =
        parikhImage R ∩ { v | ∀ j : Fin m, v (Sum.inr (j, false)) = v (Sum.inr (j, true)) } := by
      rw [Set.ext_iff]; intro v
      rw [mem_parikhImage, Set.mem_inter_iff, mem_parikhImage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, ⟨hwR, hwb⟩, rfl⟩
        exact ⟨⟨w, hwR, rfl⟩, hwb⟩
      · rintro ⟨⟨w, hwR, rfl⟩, hwb⟩
        exact ⟨w, ⟨hwR, hwb⟩, rfl⟩
    rw [hpar]
    exact hR_semi.inter hbal_semi
  exact hinter.image_hom (eraseRightHom α (Fin m × Bool))

end Papers.arxiv_2212_01301

