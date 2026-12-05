module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto,
   "Non-Returning Finite Automata With Translucent Letters", arXiv:2208.14729,
   https://arxiv.org/abs/2208.14729, DOI: https://doi.org/10.4204/EPTCS.367.10. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14729.ExamplesBasic
public import Mathlib.Computability.DFA
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Strict Inclusions and Unary Characterization

This module formalizes:
- The unconditional proof that `{ a^n b^n c^n | n ≥ 0 } ∉ L(NFAwtl)` (`main.tex:506`).
- Corollary 11 (`CorNFAwtlInnrNFAwtl`, `main.tex:615-617`): strict inclusions
  `L(NFAwtl) ⊂ L(nrNFAwtl)` and `L(DFAwtl) ⊂ L(nrDFAwtl)`.
- Proposition 12 (`PropUnAlph`, `main.tex:625-670`): a unary language is accepted by an
  `nrNFAwtl` if and only if it is regular (`Language.IsRegular`), using Cslib's
  `Cslib.Language.IsRegular.iff_epsilon_nfa`.
-/

public section

namespace Papers.arxiv_2208_14729

/-! ## `a^n b^n c^n ∉ L(NFAwtl)` and Corollary 11 (`main.tex:506, 615-617`) -/

/-- Step-indexed computation relation for `NFAwtl`. -/
private inductive NFAwtlStepsN {Q α : Type*} (A : NFAwtl Q α) :
    ℕ → NFAwtl.Config Q α → NFAwtl.Config Q α → Prop where
  | zero {c : NFAwtl.Config Q α} : NFAwtlStepsN A 0 c c
  | succ {n : ℕ} {c₁ c₂ c₃ : NFAwtl.Config Q α} :
      A.Step c₁ c₂ → NFAwtlStepsN A n c₂ c₃ → NFAwtlStepsN A (n + 1) c₁ c₃

private theorem NFAwtlStepsN.zero_eq {Q α : Type*} {A : NFAwtl Q α} {c₁ c₂ : NFAwtl.Config Q α}
    (h : NFAwtlStepsN A 0 c₁ c₂) : c₁ = c₂ := by
  cases h; rfl

private theorem nfaSteps_iff_exists_stepsN {Q α : Type*} {A : NFAwtl Q α}
    {c₁ c₂ : NFAwtl.Config Q α} : A.Steps c₁ c₂ ↔ ∃ n, NFAwtlStepsN A n c₁ c₂ := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .zero⟩
    | head hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .succ hs hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | zero => exact .refl
    | succ hs _ ih => exact .head hs ih

/-- Helper: splitting `a^i b^j c^k` at its leftmost non-translucent letter gives a deterministic
characterization of what letter is read and what remains. -/
private theorem split_abc_cases {S : Set ABC} {i j k : ℕ} {u v : List ABC} {ch : ABC}
    (hu : ∀ x ∈ u, x ∈ S) (hch : ch ∉ S)
    (hEq : u ++ ch :: v = List.replicate i .a ++ List.replicate j .b ++ List.replicate k .c) :
    (ch = .a ∧ ∃ i₀, i = i₀ + 1 ∧ u = [] ∧
      v = List.replicate i₀ .a ++ List.replicate j .b ++ List.replicate k .c) ∨
    (ch = .b ∧ (i ≥ 1 → ABC.a ∈ S) ∧ ∃ j₀, j = j₀ + 1 ∧ u = List.replicate i .a ∧
      v = List.replicate j₀ .b ++ List.replicate k .c) ∨
    (ch = .c ∧ (i ≥ 1 → ABC.a ∈ S) ∧ (j ≥ 1 → ABC.b ∈ S) ∧ ∃ k₀, k = k₀ + 1 ∧
      u = List.replicate i .a ++ List.replicate j .b ∧ v = List.replicate k₀ .c) := by
  have hmem_ch : ch ∈ List.replicate i .a ++ List.replicate j .b ++ List.replicate k .c := by
    rw [← hEq]; simp
  by_cases ha : ABC.a ∈ S
  · by_cases hb : ABC.b ∈ S
    · have hc : ABC.c ∉ S := by
        intro hcS; cases ch <;> exact hch (by assumption)
      cases k with
      | zero =>
        simp only [List.replicate_zero, List.append_nil, List.mem_append,
          List.mem_replicate] at hmem_ch
        rcases hmem_ch with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact False.elim (hch ha)
        · exact False.elim (hch hb)
      | succ k₀ =>
        have h1 : ∀ x ∈ List.replicate i .a ++ List.replicate j .b, x ∈ S := by
          intro x hx
          simp only [List.mem_append, List.mem_replicate] at hx
          rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
        obtain ⟨rfl, rfl, rfl⟩ := NFAwtl.split_unique hu hch h1 hc
          (by simpa [List.replicate_succ] using hEq)
        exact Or.inr (Or.inr ⟨rfl, fun _ => ha, fun _ => hb, k₀, rfl, rfl, rfl⟩)
    · cases j with
      | zero =>
        cases k with
        | zero =>
          simp only [List.replicate_zero, List.append_nil, List.mem_replicate] at hmem_ch
          exact False.elim (hch (hmem_ch.2 ▸ ha))
        | succ k₀ =>
          have h1 : ∀ x ∈ List.replicate i .a, x ∈ S := by
            intro x hx; simp only [List.mem_replicate] at hx; exact hx.2 ▸ ha
          have hc : ABC.c ∉ S := by
            intro hcS
            simp only [List.replicate_zero, List.append_nil, List.mem_append,
              List.mem_replicate] at hmem_ch
            rcases hmem_ch with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hch (by assumption)
          obtain ⟨rfl, rfl, rfl⟩ := NFAwtl.split_unique hu hch h1 hc
            (by simpa [List.replicate_succ] using hEq)
          exact Or.inr (Or.inr ⟨rfl, fun _ => ha, fun h => by omega, k₀, rfl, by simp, rfl⟩)
      | succ j₀ =>
        have h1 : ∀ x ∈ List.replicate i .a, x ∈ S := by
          intro x hx; simp only [List.mem_replicate] at hx; exact hx.2 ▸ ha
        obtain ⟨rfl, rfl, rfl⟩ := NFAwtl.split_unique hu hch h1 hb
          (by simpa [List.replicate_succ, List.append_assoc] using hEq)
        exact Or.inr (Or.inl ⟨rfl, fun _ => ha, j₀, rfl, rfl, rfl⟩)
  · cases i with
    | zero =>
      by_cases hb : ABC.b ∈ S
      · cases k with
        | zero =>
          simp only [List.replicate_zero, List.nil_append, List.append_nil,
            List.mem_replicate] at hmem_ch
          exact False.elim (hch (hmem_ch.2 ▸ hb))
        | succ k₀ =>
          have h1 : ∀ x ∈ List.replicate j .b, x ∈ S := by
            intro x hx; simp only [List.mem_replicate] at hx; exact hx.2 ▸ hb
          have hc : ABC.c ∉ S := by
            intro hcS
            simp only [List.replicate_zero, List.nil_append, List.mem_append,
              List.mem_replicate] at hmem_ch
            rcases hmem_ch with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hch (by assumption)
          obtain ⟨rfl, rfl, rfl⟩ := NFAwtl.split_unique hu hch h1 hc
            (by simpa [List.replicate_succ] using hEq)
          exact Or.inr (Or.inr ⟨rfl, fun h => by omega, fun _ => hb, k₀, rfl, by simp, rfl⟩)
      · cases j with
        | zero =>
          cases k with
          | zero => simp at hmem_ch
          | succ k₀ =>
            have hc : ABC.c ∉ S := by
              intro hcS
              simp only [List.replicate_zero, List.nil_append, List.mem_replicate] at hmem_ch
              exact hch (hmem_ch.2 ▸ hcS)
            obtain ⟨rfl, rfl, rfl⟩ := NFAwtl.split_unique (u₂ := []) hu hch (by simp) hc
              (by simpa [List.replicate_succ] using hEq)
            exact Or.inr (Or.inr ⟨rfl, fun h => by omega, fun h => by omega, k₀, rfl, by simp, rfl⟩)
        | succ j₀ =>
          obtain ⟨rfl, rfl, rfl⟩ := NFAwtl.split_unique (u₂ := []) hu hch (by simp) hb
            (by simpa [List.replicate_succ] using hEq)
          exact Or.inr (Or.inl ⟨rfl, fun h => by omega, j₀, rfl, by simp, rfl⟩)
    | succ i₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := NFAwtl.split_unique (u₂ := []) hu hch (by simp) ha
        (by simpa [List.replicate_succ] using hEq)
      exact Or.inl ⟨rfl, i₀, rfl, rfl, by simp [List.append_assoc]⟩

/-- Swap lemma (`a` and `b`): if an `NFAwtl` accepts `a^i b^j c^k` via a run that reads a `b`
while at least one `a` still remains, then it also accepts `a^{i-1} b a b^{j-1} c^k`. -/
private theorem nfa_swap_ab {Q : Type*} (A : NFAwtl Q ABC) {n i j k : ℕ} {q : Q}
    (h : NFAwtlStepsN A n (.running q (List.replicate (i + 1) .a ++ List.replicate (j + 1) .b ++
      List.replicate k .c)) .accept)
    (hbad_b : ¬ ∃ q₁, NFAwtlStepsN A (i + 1)
      (.running q (List.replicate (i + 1) .a ++ List.replicate (j + 1) .b ++ List.replicate k .c))
      (.running q₁ (List.replicate (j + 1) .b ++ List.replicate k .c)) ∧
      A.Steps (.running q₁ (List.replicate (j + 1) .b ++ List.replicate k .c)) .accept)
    (hno_c_while_b : ∀ m q' i' j' k' q'' u v,
      m < n →
      NFAwtlStepsN A m (.running q (List.replicate (i + 1) .a ++ List.replicate (j + 1) .b ++
        List.replicate k .c))
        (.running q' (List.replicate i' .a ++ List.replicate (j' + 1) .b ++
          List.replicate (k' + 1) .c)) →
      u = List.replicate i' .a ++ List.replicate (j' + 1) .b →
      v = List.replicate k' .c →
      A.Step (.running q' (u ++ .c :: v)) (.running q'' (u ++ v)) →
      A.Steps (.running q'' (u ++ v)) .accept → False)
    (hno_early_accept : ∀ m q' i' j' k',
      m < n →
      NFAwtlStepsN A m (.running q (List.replicate (i + 1) .a ++ List.replicate (j + 1) .b ++
        List.replicate k .c))
        (.running q' (List.replicate (i' + 1) .a ++ List.replicate j' .b ++
          List.replicate k' .c)) →
      A.Step (.running q' (List.replicate (i' + 1) .a ++ List.replicate j' .b ++
        List.replicate k' .c)) .accept → False) :
    A.Steps (.running q (List.replicate i .a ++ [.b, .a] ++ List.replicate j .b ++
      List.replicate k .c)) .accept := by
  induction n generalizing q i j k with
  | zero => cases h
  | succ n ih =>
    cases h with
    | succ hstep hrest =>
      rcases hstep.cases_running with
        ⟨q', u, v, ch, hEq, hu, ha, hq', rfl⟩ |
        ⟨_, _, _, _, _, _, _, rfl⟩ |
        ⟨hw, hacc, _⟩ | ⟨_, _, rfl⟩
      · rcases split_abc_cases hu ha hEq.symm with
          ⟨rfl, i₀, hi, rfl, rfl⟩ | ⟨rfl, hτa, j₀, hj, rfl, rfl⟩ |
          ⟨rfl, hτa, hτb, k₀, hk, rfl, rfl⟩
        · have hi' : i = i₀ := Nat.succ.inj hi
          subst hi'
          cases i with
          | zero =>
            exfalso
            apply hbad_b
            refine ⟨q', .succ ?_ .zero, nfaSteps_iff_exists_stepsN.mpr ⟨n, by simpa using hrest⟩⟩
            simpa using NFAwtl.Step.read (u := []) (a := .a)
              (v := List.replicate (j + 1) .b ++ List.replicate k .c) hu ha hq'
          | succ i₁ =>
            have hstep' : A.Step
                (.running q ([] ++ .a :: (List.replicate i₁ .a ++ [.b, .a] ++
                  List.replicate j .b ++ List.replicate k .c)))
                (.running q' ([] ++ (List.replicate i₁ .a ++ [.b, .a] ++
                  List.replicate j .b ++ List.replicate k .c))) :=
              .read (by simp) ha hq'
            have hstep_orig : A.Step
                (.running q (List.replicate (i₁ + 2) .a ++ List.replicate (j + 1) .b ++
                  List.replicate k .c))
                (.running q' (List.replicate (i₁ + 1) .a ++ List.replicate (j + 1) .b ++
                  List.replicate k .c)) := by
              have hr := NFAwtl.Step.read (u := []) (a := .a)
                (v := List.replicate (i₁ + 1) .a ++ List.replicate (j + 1) .b ++
                  List.replicate k .c) hu ha hq'
              simp only [List.nil_append, List.replicate_succ, List.cons_append,
                List.append_assoc] at hr ⊢
              exact hr
            refine .head (by simpa [List.replicate_succ, List.append_assoc] using hstep') ?_
            have hrest' : NFAwtlStepsN A n (.running q' (List.replicate (i₁ + 1) .a ++
                List.replicate (j + 1) .b ++ List.replicate k .c)) .accept := by
              simpa using hrest
            have hsub := ih hrest'
              (by rintro ⟨q₁, hr₁, ha₁⟩; exact hbad_b ⟨q₁, .succ hstep_orig hr₁, ha₁⟩)
              (fun m q₁ i' j' k' q₂ u₂ v₂ hm hr hu₂ hv₂ hs₂ ha₂ =>
                hno_c_while_b (m + 1) q₁ i' j' k' q₂ u₂ v₂ (Nat.succ_lt_succ hm)
                  (.succ hstep_orig hr) hu₂ hv₂ hs₂ ha₂)
              (fun m q₁ i' j' k' hm hr hs₁ =>
                hno_early_accept (m + 1) q₁ i' j' k' (Nat.succ_lt_succ hm)
                  (.succ hstep_orig hr) hs₁)
            simpa [List.append_assoc] using hsub
        · have hj' : j = j₀ := Nat.succ.inj hj
          subst hj'
          have hτa' : ABC.a ∈ A.tau q := hτa (Nat.succ_pos i)
          have hstep' : A.Step
              (.running q (List.replicate i .a ++ .b :: (.a :: List.replicate j .b ++
                List.replicate k .c)))
              (.running q' (List.replicate i .a ++ (.a :: List.replicate j .b ++
                List.replicate k .c))) :=
            .read (by simp [List.mem_replicate, hτa']) ha hq'
          have htarget : List.replicate i ABC.a ++ ABC.a :: (List.replicate j ABC.b ++
              List.replicate k ABC.c) =
              List.replicate (i + 1) ABC.a ++
                (List.replicate j ABC.b ++ List.replicate k ABC.c) := by
            rw [List.replicate_succ', List.append_assoc]; rfl
          refine .head (by simpa [List.append_assoc] using hstep') ?_
          rw [htarget]
          exact nfaSteps_iff_exists_stepsN.mpr ⟨n, hrest⟩
        · subst hk
          exfalso
          exact hno_c_while_b 0 q (i + 1) j k₀ q'
            (List.replicate (i + 1) .a ++ List.replicate (j + 1) .b) (List.replicate k₀ .c)
            (Nat.zero_lt_succ n) .zero rfl rfl
            (NFAwtl.Step.read hu ha hq') (nfaSteps_iff_exists_stepsN.mpr ⟨n, hrest⟩)
      · cases hrest with | succ hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
      · exact False.elim (hno_early_accept 0 q i (j + 1) k (Nat.zero_lt_succ n) .zero
          (.acceptEnd hw hacc))
      · cases hrest with | succ hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)

/-- Swap lemma (`b` and `c`): if an `NFAwtl` takes a `c`-reading step while `≥ 1` `b` remains
and then accepts, it also accepts `a^i b^{j-1} c b c^{k-1}`. -/
private theorem nfa_swap_bc {Q : Type*} (A : NFAwtl Q ABC) {i j k : ℕ} {q q' : Q}
    (hs : A.Step (.running q ((List.replicate i .a ++ List.replicate (j + 1) .b) ++
        .c :: List.replicate k .c))
      (.running q' ((List.replicate i .a ++ List.replicate (j + 1) .b) ++
        List.replicate k .c)))
    (hacc : A.Steps (.running q' ((List.replicate i .a ++ List.replicate (j + 1) .b) ++
        List.replicate k .c)) .accept) :
    A.Steps (.running q (List.replicate i .a ++ List.replicate j .b ++ [.c, .b] ++
      List.replicate k .c)) .accept := by
  rcases hs.cases_running with
    ⟨q₁, u, v, ch, hEq₁, hu, ha, hq', hEq₂⟩ |
    ⟨_, _, _, _, _, _, _, hbad⟩ | ⟨_, _, hbad⟩ | ⟨_, _, hbad⟩
  · injection hEq₂ with hqq hEqv
    subst hqq
    rcases split_abc_cases hu ha (by
      have hrep : (List.replicate i ABC.a ++ List.replicate (j + 1) ABC.b) ++
          ABC.c :: List.replicate k ABC.c =
          List.replicate i ABC.a ++ List.replicate (j + 1) ABC.b ++
          List.replicate (k + 1) ABC.c := by
        simp [List.replicate_succ]
      rw [← hrep]; exact hEq₁.symm) with
      ⟨rfl, _, _, rfl, _⟩ | ⟨rfl, _, _, _, rfl, _⟩ | ⟨rfl, hτa', hτb', k₀, hk, rfl, rfl⟩
    · have hc1 := congrArg (List.count ABC.c) hEq₁
      have hc2 := congrArg (List.count ABC.c) hEqv
      simp [List.count_replicate] at hc1 hc2; omega
    · have hc1 := congrArg (List.count ABC.c) hEq₁
      have hc2 := congrArg (List.count ABC.c) hEqv
      simp [List.count_replicate] at hc1 hc2; omega
    · have hk' : k = k₀ := Nat.succ.inj hk
      subst hk'
      have hu' : ∀ x ∈ List.replicate i .a ++ List.replicate j .b, x ∈ A.tau q := by
        intro x hx
        simp only [List.mem_append, List.mem_replicate] at hx
        rcases hx with ⟨hi, rfl⟩ | ⟨_, rfl⟩
        · exact hτa' (Nat.pos_of_ne_zero hi)
        · exact hτb' (Nat.succ_pos j)
      have hstep' : A.Step
          (.running q ((List.replicate i .a ++ List.replicate j .b) ++
            .c :: (.b :: List.replicate k .c)))
          (.running q' ((List.replicate i .a ++ List.replicate j .b) ++
            (.b :: List.replicate k .c))) :=
        .read hu' ha hq'
      have htarget : List.replicate i ABC.a ++
          (List.replicate j ABC.b ++ ABC.b :: List.replicate k ABC.c) =
          (List.replicate i ABC.a ++ List.replicate (j + 1) ABC.b) ++ List.replicate k ABC.c := by
        rw [List.append_assoc, List.replicate_succ', List.append_assoc]; rfl
      refine .head (by simpa [List.append_assoc] using hstep') ?_
      rw [htarget]
      exact hacc
  · cases hbad
  · cases hbad
  · cases hbad

/-- Direct induction on prefix length `m` for `b`-`c` swap. -/
private theorem nfa_swap_bc_prefix {Q : Type*} (A : NFAwtl Q ABC) {m i j k i' j' k' : ℕ}
    {q q' q'' : Q}
    (hpre : NFAwtlStepsN A m
      (.running q (List.replicate i .a ++ List.replicate (j + 1) .b ++ List.replicate (k + 1) .c))
      (.running q' (List.replicate i' .a ++ List.replicate (j' + 1) .b ++
        List.replicate (k' + 1) .c)))
    (hstep_c : A.Step
      (.running q' ((List.replicate i' .a ++ List.replicate (j' + 1) .b) ++
        .c :: List.replicate k' .c))
      (.running q'' ((List.replicate i' .a ++ List.replicate (j' + 1) .b) ++
        List.replicate k' .c)))
    (hacc_c : A.Steps
      (.running q'' ((List.replicate i' .a ++ List.replicate (j' + 1) .b) ++
        List.replicate k' .c)) .accept) :
    A.Steps (.running q (List.replicate i .a ++ List.replicate j .b ++ [.c, .b] ++
      List.replicate k .c)) .accept := by
  induction m generalizing q i j k with
  | zero =>
    have hCfg := NFAwtlStepsN.zero_eq hpre
    injection hCfg with hqq hEq
    subst hqq
    have hi : i = i' := by simpa [List.count_replicate] using congrArg (List.count ABC.a) hEq
    have hj : j = j' := by
      have : j + 1 = j' + 1 := by
        simpa [List.count_replicate] using congrArg (List.count ABC.b) hEq
      omega
    have hk : k = k' := by
      have : k + 1 = k' + 1 := by
        simpa [List.count_replicate] using congrArg (List.count ABC.c) hEq
      omega
    subst hi hj hk
    exact nfa_swap_bc A hstep_c hacc_c
  | succ m ih =>
    cases hpre with
    | succ hstep hrest =>
      rcases hstep.cases_running with
        ⟨q₁, u, v, ch, hEq, hu, ha, hq₁, rfl⟩ |
        ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · rcases split_abc_cases hu ha hEq.symm with
          ⟨rfl, i₀, hi, rfl, rfl⟩ | ⟨rfl, hτa, j₀, hj, rfl, rfl⟩ |
          ⟨rfl, hτa, hτb, k₀, hk, rfl, rfl⟩
        · subst hi
          have hstep' : A.Step
              (.running q ([] ++ .a :: (List.replicate i₀ .a ++ List.replicate j .b ++
                [.c, .b] ++ List.replicate k .c)))
              (.running q₁ ([] ++ (List.replicate i₀ .a ++ List.replicate j .b ++
                [.c, .b] ++ List.replicate k .c))) :=
            .read (by simp) ha hq₁
          exact .head (by simpa [List.replicate_succ] using hstep') (ih (by simpa using hrest))
        · have hj' : j = j₀ := Nat.succ.inj hj
          subst hj'
          cases j with
          | zero =>
            exfalso
            have hle : ∀ t c₁ c₂, NFAwtlStepsN A t c₁ c₂ →
                ∀ q₁ w₁ q₂ w₂, c₁ = .running q₁ w₁ → c₂ = .running q₂ w₂ →
                  w₂.count ABC.b ≤ w₁.count ABC.b := by
              intro t c₁ c₂ ht
              induction ht with
              | zero => intro _ _ _ _ h1 h2; rw [h1] at h2; cases h2; exact le_rfl
              | succ hs _ iht =>
                intro q₁ w₁ q₂ w₂ h1 h2; subst h1
                rcases hs.cases_running with
                  ⟨q', u, v, ch, rfl, _, _, _, rfl⟩ |
                  ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                · have := iht _ _ _ _ rfl h2
                  simp only [List.count_append, List.count_cons] at this ⊢
                  omega
                · rename_i hr; cases hr with
                  | zero => cases h2
                  | succ hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
                · rename_i hr; cases hr with
                  | zero => cases h2
                  | succ hbad _ => exact False.elim (NFAwtl.not_step_accept hbad)
                · rename_i hr; cases hr with
                  | zero => cases h2
                  | succ hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
            have := hle m _ _ hrest _ _ _ _ rfl rfl
            simp [List.count_replicate] at this
          | succ j₁ =>
            have hstep' : A.Step
                (.running q (List.replicate i .a ++ .b :: (List.replicate j₁ .b ++
                  [.c, .b] ++ List.replicate k .c)))
                (.running q₁ (List.replicate i .a ++ (List.replicate j₁ .b ++
                  [.c, .b] ++ List.replicate k .c))) :=
              .read hu ha hq₁
            refine .head (by simpa [List.replicate_succ, List.append_assoc] using hstep') ?_
            have hrest' : NFAwtlStepsN A m
                (.running q₁ (List.replicate i .a ++ List.replicate (j₁ + 1) .b ++
                  List.replicate (k + 1) .c))
                (.running q' (List.replicate i' .a ++ List.replicate (j' + 1) .b ++
                  List.replicate (k' + 1) .c)) := by
              simpa [List.append_assoc] using hrest
            exact by simpa [List.append_assoc] using ih hrest'
        · have hk' : k = k₀ := Nat.succ.inj hk
          subst hk'
          exact nfa_swap_bc A (NFAwtl.Step.read hu ha hq₁)
            ((nfaSteps_iff_exists_stepsN.mpr ⟨m, hrest⟩).trans
              (.head (by simpa [List.replicate_succ] using hstep_c) hacc_c))
      · cases hrest with | succ hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
      · cases hrest with | succ hbad _ => exact False.elim (NFAwtl.not_step_accept hbad)
      · cases hrest with | succ hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)

/-- Helper: if an `NFAwtl` runs on `a^i b^j c^k`, every step preserves the `a^i b^j c^k` form. -/
private theorem nfa_steps_abc_form {Q : Type*} (A : NFAwtl Q ABC) {m i j k : ℕ}
    {q q' : Q} {w' : List ABC}
    (h : NFAwtlStepsN A m
      (.running q (List.replicate i .a ++ List.replicate j .b ++ List.replicate k .c))
      (.running q' w')) :
    ∃ i' j' k', i' ≤ i ∧ j' ≤ j ∧ k' ≤ k ∧
      w' = List.replicate i' .a ++ List.replicate j' .b ++ List.replicate k' .c := by
  induction m generalizing q i j k with
  | zero =>
    cases h
    exact ⟨i, j, k, le_rfl, le_rfl, le_rfl, rfl⟩
  | succ m ih =>
    cases h with
    | succ hstep hrest =>
      rcases hstep.cases_running with
        ⟨q₁, u, v, ch, hEq, hu, ha, _, rfl⟩ |
        ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · rcases split_abc_cases hu ha hEq.symm with
          ⟨rfl, i₀, hi, rfl, rfl⟩ | ⟨rfl, _, j₀, hj, rfl, rfl⟩ | ⟨rfl, _, _, k₀, hk, rfl, rfl⟩
        · subst hi
          obtain ⟨i', j', k', h1, h2, h3, hw⟩ := ih (by simpa using hrest)
          exact ⟨i', j', k', by omega, h2, h3, hw⟩
        · subst hj
          obtain ⟨i', j', k', h1, h2, h3, hw⟩ := ih (by simpa [List.append_assoc] using hrest)
          exact ⟨i', j', k', h1, by omega, h3, hw⟩
        · subst hk
          obtain ⟨i', j', k', h1, h2, h3, hw⟩ := ih hrest
          exact ⟨i', j', k', h1, h2, by omega, hw⟩
      · cases hrest with | succ hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
      · cases hrest with | succ hbad _ => exact False.elim (NFAwtl.not_step_accept hbad)
      · cases hrest with | succ hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)

/-- Helper: `a^{n-1} b a b^{n-1} c^n ∉ langABC`. -/
private theorem swap_ab_not_mem_langABC (i j k : ℕ) :
    List.replicate i .a ++ [.b, .a] ++ List.replicate j .b ++ List.replicate k .c ∉ langABC := by
  intro hm
  rcases mem_langABC_iff.mp hm with ⟨m, hm⟩
  have h1 : (List.replicate i ABC.a ++ [ABC.b, ABC.a] ++ List.replicate j ABC.b ++
      List.replicate k ABC.c)[i]? = some ABC.b := by
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp)]
    simp
  have h2 : (List.replicate i ABC.a ++ [ABC.b, ABC.a] ++ List.replicate j ABC.b ++
      List.replicate k ABC.c)[i + 1]? = some ABC.a := by
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp)]
    simp
  rw [hm] at h1 h2
  by_cases hi : i < m
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega)] at h1
    have : ABC.b ∈ List.replicate m .a := List.mem_of_getElem? h1
    simp [List.mem_replicate] at this
  · rw [List.append_assoc, List.getElem?_append_right (by simp; omega)] at h2
    have : ABC.a ∈ List.replicate m .b ++ List.replicate m .c := List.mem_of_getElem? h2
    simp [List.mem_replicate] at this

/-- Helper: `a^i b^j c b c^k ∉ langABC`. -/
private theorem swap_bc_not_mem_langABC (i j k : ℕ) :
    List.replicate i .a ++ List.replicate j .b ++ [.c, .b] ++ List.replicate k .c ∉ langABC := by
  intro hm
  rcases mem_langABC_iff.mp hm with ⟨m, hm⟩
  have h1 : (List.replicate i ABC.a ++ List.replicate j ABC.b ++ [ABC.c, ABC.b] ++
      List.replicate k ABC.c)[i + j]? = some ABC.c := by
    rw [List.append_assoc, List.getElem?_append_right (by simp)]
    simp
  have h2 : (List.replicate i ABC.a ++ List.replicate j ABC.b ++ [ABC.c, ABC.b] ++
      List.replicate k ABC.c)[i + j + 1]? = some ABC.b := by
    rw [List.append_assoc, List.getElem?_append_right (by simp)]
    simp
  rw [hm] at h1 h2
  by_cases hij : i + j < 2 * m
  · rw [List.getElem?_append_left (by simp; omega)] at h1
    have : ABC.c ∈ List.replicate m .a ++ List.replicate m .b := List.mem_of_getElem? h1
    simp [List.mem_replicate] at this
  · rw [List.getElem?_append_right (by simp; omega)] at h2
    have : ABC.b ∈ List.replicate m .c := List.mem_of_getElem? h2
    simp [List.mem_replicate] at this

/-- Extracting the chain of pure `a`-reading steps when `ABC.a ∉ tail`. -/
private theorem nfa_pure_a_steps_of_not_mem {Q : Type*} (A : NFAwtl Q ABC) {r : ℕ}
    {q₁ q₂ : Q} {tail : List ABC} (htail : ABC.a ∉ tail)
    (h : NFAwtlStepsN A r (.running q₁ (List.replicate r .a ++ tail)) (.running q₂ tail)) :
    ∃ f : Fin (r + 1) → Q, f 0 = q₁ ∧ f ⟨r, Nat.lt_succ_self r⟩ = q₂ ∧
      ∀ (i : Fin r), ABC.a ∉ A.tau (f i.castSucc) ∧ f i.succ ∈ A.delta (f i.castSucc) .a := by
  induction r generalizing q₁ with
  | zero =>
    have hCfg := NFAwtlStepsN.zero_eq h
    injection hCfg with hqq _
    subst hqq
    exact ⟨fun _ => q₁, rfl, rfl, fun i => Fin.elim0 i⟩
  | succ r ih =>
    cases h with
    | succ hstep hrest =>
      rcases hstep.cases_running with
        ⟨q', u, v, ch, hEq, hu, ha, hq', rfl⟩ |
        ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · have hcount_step : ∀ t c₁ c₂, NFAwtlStepsN A t c₁ c₂ →
            ∀ s₁ w₁ s₂ w₂, c₁ = .running s₁ w₁ → c₂ = .running s₂ w₂ →
              w₁.count ABC.a ≤ w₂.count ABC.a + t := by
          intro t c₁ c₂ ht
          induction ht with
          | zero => intro _ _ _ _ h1 h2; rw [h1] at h2; cases h2; omega
          | succ hs _ iht =>
            intro s₁ w₁ s₂ w₂ h1 h2; subst h1
            rcases hs.cases_running with
              ⟨_, u, v, ch, rfl, _, _, _, rfl⟩ |
              ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
            · have := iht _ _ _ _ rfl h2
              simp only [List.count_append, List.count_cons] at this ⊢
              split_ifs at this ⊢ <;> omega
            · rename_i hr; cases hr with
              | zero => cases h2
              | succ hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
            · rename_i hr; cases hr with
              | zero => cases h2
              | succ hbad _ => exact False.elim (NFAwtl.not_step_accept hbad)
            · rename_i hr; cases hr with
              | zero => cases h2
              | succ hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
        have hcnt := hcount_step r _ _ hrest _ _ _ _ rfl rfl
        have hta : tail.count ABC.a = 0 := List.count_eq_zero.mpr htail
        have hcnt_uv : (u ++ v).count ABC.a ≤ r := by omega
        have hcnt_eq : (u ++ ch :: v).count ABC.a = r + 1 := by
          rw [← hEq, List.count_append, List.count_replicate_self, hta]
        have hch : ch = .a := by
          simp only [List.count_append, List.count_cons, beq_iff_eq] at hcnt_uv hcnt_eq
          by_contra hne
          simp only [hne, ↓reduceIte, add_zero] at hcnt_eq
          omega
        subst hch
        have hu' : u = [] := by
          cases u with
          | nil => rfl
          | cons x _ =>
            have hx : x = .a := by
              simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hEq
              exact hEq.1.symm
            exact False.elim (ha (hx ▸ hu x List.mem_cons_self))
        subst hu'
        simp only [List.nil_append, List.replicate_succ, List.cons_append,
          List.cons.injEq, true_and] at hEq
        subst hEq
        obtain ⟨f, hf0, hfr, hstep_f⟩ := ih (by simpa using hrest)
        refine ⟨Fin.cons q₁ f, rfl, ?_, fun i => ?_⟩
        · have hidx : (⟨r + 1, Nat.lt_succ_self (r + 1)⟩ : Fin (r + 2)) =
              Fin.succ ⟨r, Nat.lt_succ_self r⟩ := rfl
          rw [hidx, Fin.cons_succ]
          exact hfr
        refine Fin.cases ?_ ?_ i
        · simp [hf0, ha, hq']
        · intro j
          simpa using hstep_f j
      · cases hrest with | succ hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
      · cases hrest with | succ hbad _ => exact False.elim (NFAwtl.not_step_accept hbad)
      · cases hrest with | succ hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)

/-- Replaying a chain of pure `a`-reading transitions on `a^k ++ tail`. -/
private theorem nfa_replay_a_chain {Q : Type*} (A : NFAwtl Q ABC) {m : ℕ}
    (f : Fin (m + 1) → Q)
    (hf : ∀ i : Fin m, ABC.a ∉ A.tau (f i.castSucc) ∧ f i.succ ∈ A.delta (f i.castSucc) .a)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m) (tail : List ABC) :
    A.Steps (.running (f ⟨i, by omega⟩) (List.replicate (j - i) .a ++ tail))
      (.running (f ⟨j, by omega⟩) tail) := by
  induction hd : j - i generalizing i with
  | zero =>
    have : i = j := by omega
    subst this
    simpa using Relation.ReflTransGen.refl
  | succ d ih =>
    have hi : i < m := by omega
    obtain ⟨ha, hδ⟩ := hf ⟨i, hi⟩
    have hstep : A.Step
        (.running (f ⟨i, by omega⟩) ([] ++ .a :: (List.replicate d .a ++ tail)))
        (.running (f ⟨i + 1, by omega⟩) ([] ++ (List.replicate d .a ++ tail))) :=
      .read (by simp) ha hδ
    exact .head (by simpa [List.replicate_succ] using hstep) (ih (i + 1) (by omega) (by omega))

/-- Fact cited on `main.tex:506` (`otto185`), proved unconditionally under standard Lean axioms:
`{ a^n b^n c^n | n ≥ 0 } ∉ L(NFAwtl)`. -/
theorem langABC_not_inNFAwtl : ¬ InNFAwtl langABC := by
  intro h
  obtain ⟨Q, hQ, A, hlang⟩ := inNFAwtl_iff.mp h
  classical
  have _ : Fintype Q := Fintype.ofFinite Q
  let n := Fintype.card Q + 1
  have hn_pos : 1 ≤ n := Nat.succ_pos _
  have hmem : List.replicate n .a ++ List.replicate n .b ++ List.replicate n .c ∈ A.language := by
    rw [hlang, mem_langABC_iff]; exact ⟨n, rfl⟩
  rw [NFAwtl.mem_language_iff, NFAwtl.accepts_iff] at hmem
  obtain ⟨q₀, hq₀, hsteps⟩ := hmem
  obtain ⟨N, hN⟩ := nfaSteps_iff_exists_stepsN.mp hsteps
  -- Step 1: No `c` can be read while `≥ 1` `b` remains (by `b`-`c` swap).
  have hno_c : ∀ m q' i' j' k' q'' u v, m < N →
      NFAwtlStepsN A m
        (.running q₀ (List.replicate n .a ++ List.replicate n .b ++ List.replicate n .c))
        (.running q' (List.replicate i' .a ++ List.replicate (j' + 1) .b ++
          List.replicate (k' + 1) .c)) →
      u = List.replicate i' .a ++ List.replicate (j' + 1) .b →
      v = List.replicate k' .c →
      A.Step (.running q' (u ++ .c :: v)) (.running q'' (u ++ v)) →
      A.Steps (.running q'' (u ++ v)) .accept → False := by
    intro m q' i' j' k' q'' u v _ hpre hu hv hs hacc
    subst hu hv
    have hsw := nfa_swap_bc_prefix A
      (i := n) (j := n - 1) (k := n - 1)
      (by simpa [Nat.sub_add_cancel hn_pos] using hpre) hs hacc
    have hbad : List.replicate n .a ++ List.replicate (n - 1) .b ++ [.c, .b] ++
        List.replicate (n - 1) .c ∈ langABC := by
      rw [← hlang, NFAwtl.mem_language_iff, NFAwtl.accepts_iff]
      exact ⟨q₀, hq₀, hsw⟩
    exact swap_bc_not_mem_langABC n (n - 1) (n - 1) hbad
  -- Step 2: No accepting step can occur while `≥ 1` `a` remains (by `a`-shift).
  have hno_early : ∀ m q' i' j' k', m < N →
      NFAwtlStepsN A m
        (.running q₀ (List.replicate n .a ++ List.replicate n .b ++ List.replicate n .c))
        (.running q' (List.replicate (i' + 1) .a ++ List.replicate j' .b ++
          List.replicate k' .c)) →
      A.Step (.running q' (List.replicate (i' + 1) .a ++ List.replicate j' .b ++
        List.replicate k' .c)) .accept → False := by
    intro m q' i' j' k' _ hpre hacc
    exact False.elim (by
      have hshift : ∀ t q₁ i₁ j₁ k₁ q₂ i₂ j₂ k₂,
          NFAwtlStepsN A t
            (.running q₁ (List.replicate i₁ .a ++ List.replicate j₁ .b ++ List.replicate k₁ .c))
            (.running q₂ (List.replicate (i₂ + 1) .a ++ List.replicate j₂ .b ++
              List.replicate k₂ .c)) →
          A.Step (.running q₂ (List.replicate (i₂ + 1) .a ++ List.replicate j₂ .b ++
              List.replicate k₂ .c)) .accept →
          A.Steps (.running q₁ (List.replicate (i₁ + 1) .a ++ List.replicate j₁ .b ++
              List.replicate k₁ .c)) .accept := by
        intro t
        induction t with
        | zero =>
          intro q₁ i₁ j₁ k₁ q₂ i₂ j₂ k₂ h0 hs
          have hCfg := NFAwtlStepsN.zero_eq h0
          injection hCfg with hqq hEq
          subst hqq
          have hi : i₁ = i₂ + 1 := by
            simpa [List.count_replicate] using congrArg (List.count ABC.a) hEq
          have hj : j₁ = j₂ := by
            simpa [List.count_replicate] using congrArg (List.count ABC.b) hEq
          have hk : k₁ = k₂ := by
            simpa [List.count_replicate] using congrArg (List.count ABC.c) hEq
          subst hi hj hk
          rcases hs.cases_running with
            ⟨_, _, _, _, _, _, _, _, hbad⟩ | ⟨_, _, _, _, _, _, _, hbad⟩ |
            ⟨hw, hacc', _⟩ | ⟨_, _, hbad⟩
          · cases hbad
          · cases hbad
          · refine .head (.acceptEnd (fun x hx => ?_) hacc') .refl
            have ha : ABC.a ∈ A.tau q₁ := hw .a (by simp [List.mem_replicate])
            simp only [List.mem_append, List.mem_replicate] at hx
            rcases hx with (⟨_, rfl⟩ | ⟨hj, rfl⟩) | ⟨hk, rfl⟩
            · exact ha
            · exact hw .b (by simp [List.mem_replicate, hj])
            · exact hw .c (by simp [List.mem_replicate, hk])
          · cases hbad
        | succ t iht =>
          intro q₁ i₁ j₁ k₁ q₂ i₂ j₂ k₂ hst hs
          cases hst with
          | succ hstep hrest =>
            rcases hstep.cases_running with
              ⟨q₁', u, v, ch, hEq, hu, ha, hq₁', rfl⟩ |
              ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
            · have hi₁_pos : 1 ≤ i₁ := by
                obtain ⟨i₃, _, _, hi3, _, _, hw3⟩ := nfa_steps_abc_form A
                  (.succ (hEq ▸ NFAwtl.Step.read hu ha hq₁') hrest)
                have := congrArg (List.count ABC.a) hw3
                simp [List.count_replicate] at this
                omega
              rcases split_abc_cases hu ha hEq.symm with
                ⟨rfl, i₀, hi, rfl, rfl⟩ | ⟨rfl, hτa, j₀, hj, rfl, rfl⟩ |
                ⟨rfl, hτa, hτb, k₀, hk, rfl, rfl⟩
              · subst hi
                have hs' : A.Step
                    (.running q₁ ([] ++ .a :: (List.replicate (i₀ + 1) .a ++ List.replicate j₁ .b ++
                      List.replicate k₁ .c)))
                    (.running q₁' ([] ++ (List.replicate (i₀ + 1) .a ++ List.replicate j₁ .b ++
                      List.replicate k₁ .c))) :=
                  .read (by simp) ha hq₁'
                exact .head (by simpa [List.replicate_succ] using hs')
                  (iht q₁' i₀ j₁ k₁ q₂ i₂ j₂ k₂ (by simpa using hrest) hs)
              · subst hj
                have hτa' := hτa hi₁_pos
                have hs' : A.Step
                    (.running q₁ (List.replicate (i₁ + 1) .a ++ .b ::
                      (List.replicate j₀ .b ++ List.replicate k₁ .c)))
                    (.running q₁' (List.replicate (i₁ + 1) .a ++
                      (List.replicate j₀ .b ++ List.replicate k₁ .c))) :=
                  .read (by simp [List.mem_replicate, hτa']) ha hq₁'
                exact .head (by simpa [List.replicate_succ, List.append_assoc] using hs')
                  (iht q₁' i₁ j₀ k₁ q₂ i₂ j₂ k₂ (by simpa [List.append_assoc] using hrest) hs)
              · subst hk
                have hτa' := hτa hi₁_pos
                have hu' : ∀ x ∈ List.replicate (i₁ + 1) .a ++ List.replicate j₁ .b,
                    x ∈ A.tau q₁ := by
                  intro x hx
                  simp only [List.mem_append, List.mem_replicate] at hx
                  rcases hx with ⟨_, rfl⟩ | ⟨hj, rfl⟩
                  · exact hτa'
                  · exact hτb (Nat.pos_of_ne_zero hj)
                have hs' : A.Step
                    (.running q₁ ((List.replicate (i₁ + 1) .a ++ List.replicate j₁ .b) ++
                      .c :: List.replicate k₀ .c))
                    (.running q₁' ((List.replicate (i₁ + 1) .a ++ List.replicate j₁ .b) ++
                      List.replicate k₀ .c)) :=
                  .read hu' ha hq₁'
                exact .head (by simpa [List.replicate_succ] using hs')
                  (iht q₁' i₁ j₁ k₀ q₂ i₂ j₂ k₂ hrest hs)
            · cases hrest with | succ hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
            · cases hrest with | succ hbad _ => exact False.elim (NFAwtl.not_step_accept hbad)
            · cases hrest with | succ hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
      have hbad : List.replicate (n + 1) .a ++ List.replicate n .b ++ List.replicate n .c ∈
          langABC := by
        rw [← hlang, NFAwtl.mem_language_iff, NFAwtl.accepts_iff]
        exact ⟨q₀, hq₀, hshift m q₀ n n n q' i' j' k' hpre hacc⟩
      rcases mem_langABC_iff.mp hbad with ⟨r, hr⟩
      have ha := congrArg (List.count ABC.a) hr
      have hb := congrArg (List.count ABC.b) hr
      simp [List.count_replicate] at ha hb
      omega)
  -- Step 3: By `nfa_swap_ab`, the first `n` steps MUST read all `n` copies of `a`!
  have hfirst_n : ∃ q₁, NFAwtlStepsN A n
      (.running q₀ (List.replicate n .a ++ List.replicate n .b ++ List.replicate n .c))
      (.running q₁ (List.replicate n .b ++ List.replicate n .c)) ∧
      A.Steps (.running q₁ (List.replicate n .b ++ List.replicate n .c)) .accept := by
    by_contra hnot
    have hsw := nfa_swap_ab A (i := n - 1) (j := n - 1) (k := n)
      (by simpa [Nat.sub_add_cancel hn_pos] using hN)
      (by simpa [Nat.sub_add_cancel hn_pos] using hnot)
      (by simpa [Nat.sub_add_cancel hn_pos] using hno_c)
      (by simpa [Nat.sub_add_cancel hn_pos] using hno_early)
    have hbad : List.replicate (n - 1) .a ++ [.b, .a] ++ List.replicate (n - 1) .b ++
        List.replicate n .c ∈ langABC := by
      rw [← hlang, NFAwtl.mem_language_iff, NFAwtl.accepts_iff]
      exact ⟨q₀, hq₀, hsw⟩
    exact swap_ab_not_mem_langABC (n - 1) (n - 1) n hbad
  -- Step 4: Pigeonhole principle on the `n + 1 > |Q|` states during the first `n` `a`-reads!
  obtain ⟨q₁, hn_a, hacc_bc⟩ := hfirst_n
  have hnot_mem_a : ABC.a ∉ List.replicate n .b ++ List.replicate n .c := by
    simp [List.mem_replicate]
  obtain ⟨f, hf0, hfn, hchain⟩ := nfa_pure_a_steps_of_not_mem A hnot_mem_a
    (by simpa [List.append_assoc] using hn_a)
  have hcard : Fintype.card Q < Fintype.card (Fin (n + 1)) := by
    simp [n]
  obtain ⟨idx₁, idx₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : idx₁ < idx₂ generalizing idx₁ idx₂
  · exact this idx₂ idx₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let tail : List ABC := List.replicate n .b ++ List.replicate n .c
  have hpart1 : A.Steps
      (.running q₀ (List.replicate (idx₁.1 + (n - idx₂.1)) .a ++ tail))
      (.running (f idx₁) (List.replicate (n - idx₂.1) .a ++ tail)) := by
    rw [← hf0, List.replicate_add, List.append_assoc]
    simpa using nfa_replay_a_chain A f hchain 0 idx₁.1 (Nat.zero_le _) (by omega)
      (List.replicate (n - idx₂.1) .a ++ tail)
  have hpart2 : A.Steps
      (.running (f idx₂) (List.replicate (n - idx₂.1) .a ++ tail))
      (.running q₁ tail) := by
    rw [← hfn]
    exact nfa_replay_a_chain A f hchain idx₂.1 n (by omega) le_rfl tail
  have hbad_mem : List.replicate (idx₁.1 + (n - idx₂.1)) .a ++ List.replicate n .b ++
      List.replicate n .c ∈ langABC := by
    rw [← hlang, NFAwtl.mem_language_iff, NFAwtl.accepts_iff]
    refine ⟨q₀, hq₀, ?_⟩
    rw [List.append_assoc]
    exact hpart1.trans ((heq ▸ hpart2).trans hacc_bc)
  rcases mem_langABC_iff.mp hbad_mem with ⟨r, hr⟩
  have hca := congrArg (List.count ABC.a) hr
  have hcb := congrArg (List.count ABC.b) hr
  simp [List.count_replicate] at hca hcb
  omega

/-- **Corollary 11 (`CorNFAwtlInnrNFAwtl`, `main.tex:615-617`)**:
`L(NFAwtl) ⊂ L(nrNFAwtl)` and `L(DFAwtl) ⊂ L(nrDFAwtl)`. -/
theorem corNFAwtlInNrNFAwtl :
    ({ L : Language ABC | InNFAwtl L } ⊂ { L : Language ABC | InNrNFAwtl L }) ∧
    ({ L : Language ABC | InDFAwtl L } ⊂ { L : Language ABC | InNrDFAwtl L }) := by
  have hlang_in_nrDFA : InNrDFAwtl langABC := by
    rw [← ex1Auto_language]
    exact inNrDFAwtl_of_finite ex1Auto ex1Auto_isDet
  have hlang_in_nrNFA : InNrNFAwtl langABC := inNrDFAwtl_subset_inNrNFAwtl hlang_in_nrDFA
  have hlang_not_DFA : ¬ InDFAwtl langABC := fun h =>
    langABC_not_inNFAwtl (inDFAwtl_subset_inNFAwtl h)
  refine ⟨⟨fun _ h => inNFAwtl_subset_inNrNFAwtl h, fun hsub => ?_⟩,
    ⟨fun _ h => inDFAwtl_subset_inNrDFAwtl h, fun hsub => ?_⟩⟩
  · exact langABC_not_inNFAwtl (hsub hlang_in_nrNFA)
  · exact hlang_not_DFA (hsub hlang_in_nrDFA)

/-! ## Proposition 12: Unary Languages Accepted by `nrNFAwtl` (`main.tex:625-670`) -/

/-- Any regular language is accepted by a `DFAwtl` (with empty translucency sets). -/
theorem isRegular_subset_inDFAwtl {α : Type*} {L : Language α} (h : L.IsRegular) :
    InDFAwtl L := by
  obtain ⟨Q, hfin, dfa, rfl⟩ := h
  let A : NFAwtl Q α :=
    { tau := fun _ => ∅
      init := {dfa.start}
      accept := dfa.accept
      delta := fun q a => {dfa.step q a}
      translucent_delta := fun _ _ ha => ha.elim }
  have hdet : A.IsDet := by
    rw [NFAwtl.isDet_iff]
    exact ⟨⟨dfa.start, rfl, fun _ h => h⟩, fun _ _ _ hx _ hy => hx.trans hy.symm⟩
  have hlang : A.language = dfa.accepts := by
    have hsteps_iff : ∀ (q : Q) (w : List α),
        A.Steps (.running q w) .accept ↔ dfa.evalFrom q w ∈ dfa.accept := by
      intro q w
      induction w generalizing q with
      | nil =>
        constructor
        · intro hst
          cases hst using Relation.ReflTransGen.head_induction_on with
          | head hstep hrest =>
            rcases hstep.cases_running with
              ⟨_, u, _, _, hEq, _, _, _, _⟩ | ⟨u, _, _, hEq, _, _, _, _⟩ |
              ⟨_, hacc, _⟩ | ⟨_, _, rfl⟩
            · cases u <;> simp at hEq
            · cases u <;> simp at hEq
            · exact hacc
            · cases hrest using Relation.ReflTransGen.head_induction_on with
              | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
        · intro hacc
          exact .head (.acceptEnd (by simp) hacc) .refl
      | cons a v ih =>
        constructor
        · intro hst
          cases hst using Relation.ReflTransGen.head_induction_on with
          | head hstep hrest =>
            rcases hstep.cases_running with
              ⟨q', u, v', ch, hEq, hu, _, hq', rfl⟩ |
              ⟨_, _, ch, _, _, _, hδ, _⟩ | ⟨hw, _, _⟩ | ⟨hw, _, _⟩
            · have hu' : u = [] := by
                cases u with | nil => rfl | cons x _ => exact False.elim (hu x List.mem_cons_self)
              subst hu'
              simp only [List.nil_append, List.cons.injEq] at hEq
              obtain ⟨rfl, rfl⟩ := hEq
              simp only [A, Set.mem_singleton_iff] at hq'
              subst hq'
              exact (ih (dfa.step q a)).mp (by simpa using hrest)
            · have : dfa.step q ch ∈ (∅ : Set Q) := hδ ▸ Set.mem_singleton _
              exact this.elim
            · exact False.elim (hw a List.mem_cons_self)
            · exact False.elim (hw a List.mem_cons_self)
        · intro hacc
          have h1 : A.Step (.running q ([] ++ a :: v)) (.running (dfa.step q a) ([] ++ v)) :=
            .read (by simp) (by simp [A]) rfl
          exact .head (by simpa using h1) ((ih (dfa.step q a)).mpr hacc)
    ext w
    simp only [NFAwtl.mem_language_iff, NFAwtl.accepts_iff, DFA.mem_accepts, DFA.eval]
    constructor
    · rintro ⟨q, hq, hst⟩
      simp only [A, Set.mem_singleton_iff] at hq; subst hq
      exact (hsteps_iff dfa.start w).mp hst
    · intro hacc
      exact ⟨dfa.start, rfl, (hsteps_iff dfa.start w).mpr hacc⟩
  rw [← hlang]
  have _ : Finite Q := Fintype.finite hfin
  exact inDFAwtl_of_finite A hdet

/-- Every regular language is accepted by an `nrDFAwtl` (and hence by an `nrNFAwtl`). -/
theorem isRegular_subset_inNrDFAwtl {α : Type*} {L : Language α} (h : L.IsRegular) :
    InNrDFAwtl L :=
  inDFAwtl_subset_inNrDFAwtl (isRegular_subset_inDFAwtl h)

/-- Helper: in a unary alphabet (`Unique α`), every configuration reachable by an `nrNFAwtl`
from `running [] q₀ w` has `left = []`. -/
private theorem unary_left_nil {Q α : Type*} [Unique α] (A : NrNFAwtl Q α)
    {q₀ q : Q} {w x u : List α}
    (h : A.Steps (.running [] q₀ w) (.running x q u)) : x = [] := by
  suffices ∀ c₁ c₂, A.Steps c₁ c₂ →
      (∀ x₁ q₁ u₁, c₁ = .running x₁ q₁ u₁ → x₁ = []) →
      (∀ x₂ q₂ u₂, c₂ = .running x₂ q₂ u₂ → x₂ = []) by
    exact this _ _ h (fun _ _ _ hc => by injection hc with h _; exact h.symm) x q u rfl
  intro c₁ c₂ hst
  induction hst with
  | refl => intro h1; exact h1
  | tail _ hstep ih =>
    intro h1 x₂ q₂ u₂ hc₂
    have hmid := ih h1
    subst hc₂
    cases hstep with
    | @read q₁ _ x₁ u₁ _ a hu ha _ =>
      have hx₁ := hmid x₁ q₁ _ rfl
      have hu₁ : u₁ = [] := by
        cases u₁ with
        | nil => rfl
        | cons b _ =>
          have hba : b = a := Subsingleton.elim b a
          exact False.elim (ha (hba ▸ hu b List.mem_cons_self))
      simp [hx₁, hu₁]
    | restart _ _ _ => rfl

/-- Two-mode `εNA` simulating a unary `nrNFAwtl` `A` that accepts only on empty tape:
`false` = reading mode (reads `a` when `a ∉ τ(q)`, takes `ε`-restart when `a ∈ τ(q)`, or
nondeterministically switches to end-of-tape mode `true`), `true` = end-of-tape mode (only
`ε`-restarts, accepting when `δ(q, ◁) = Accept`). -/
private def unaryToEpsilonNA {Q α : Type*} [Unique α] (A : NrNFAwtl Q α) :
    Cslib.Automata.εNA.FinAcc (Q × Bool) α where
  Tr s₁ μ s₂ :=
    match s₁.2, μ, s₂.2 with
    | false, some a, false => a ∉ A.tau s₁.1 ∧ s₂.1 ∈ A.delta s₁.1 a
    | false, none, false =>
      (default : α) ∈ A.tau s₁.1 ∧ ∃ S, A.deltaEnd s₁.1 = .cont S ∧ s₂.1 ∈ S
    | false, none, true => s₂.1 = s₁.1
    | true, none, true => ∃ S, A.deltaEnd s₁.1 = .cont S ∧ s₂.1 ∈ S
    | _, _, _ => False
  start := { s | s.1 ∈ A.init ∧ s.2 = false }
  accept := { s | s.2 = true ∧ A.deltaEnd s.1 = .accept }

/-- **Proposition 12 (`PropUnAlph`, `main.tex:625-670`)**: A language over a unary alphabet
(`Unique α`, e.g. `{a}`) is accepted by an `nrNFAwtl` if and only if it is regular. -/
theorem propUnAlph {α : Type*} [Unique α] {L : Language α} :
    InNrNFAwtl L ↔ L.IsRegular := by
  constructor
  · intro h
    obtain ⟨Q, hQ, A₀, rfl⟩ := inNrNFAwtl_iff.mp h
    obtain ⟨Q', hQ', A, hlang, _, hemp, _⟩ := lemNFnrNFAwtl A₀
    rw [← hlang, Cslib.Language.IsRegular.iff_epsilon_nfa]
    refine ⟨Q' × Bool, inferInstance, unaryToEpsilonNA A, ?_⟩
    ext w
    rw [Cslib.Automata.εNA.FinAcc.mem_language_iff, NrNFAwtl.mem_language_iff,
      NrNFAwtl.accepts_iff]
    constructor
    · rintro ⟨⟨q₀, b₀⟩, ⟨hq₀, rfl⟩, ⟨qf, bf⟩, ⟨rfl, hacc⟩, μs, hred, hmtr⟩
      refine ⟨q₀, hq₀, ?_⟩
      -- Convert `MTr` to `A.Steps` on `μs.reduceOption`.
      have hsim : ∀ s₁ μs s₂, (unaryToEpsilonNA A).MTr s₁ μs s₂ →
          s₂.2 = true → A.deltaEnd s₂.1 = .accept →
          (s₁.2 = true → μs.reduceOption = []) ∧
          A.Steps (.running [] s₁.1 μs.reduceOption) .accept := by
        intro s₁ μs s₂ hm hs₂_t hs₂_acc
        induction hm with
        | refl =>
          refine ⟨fun _ => rfl, ?_⟩
          exact .head (.acceptEnd (by simp) hs₂_acc) .refl
        | @stepL s₁ μ sm μs' s₂ htr _ ih =>
          obtain ⟨htrue, hst⟩ := ih hs₂_t hs₂_acc
          rcases s₁ with ⟨q₁, b₁⟩
          rcases sm with ⟨qm, bm⟩
          cases b₁ with
          | false =>
            cases μ with
            | some a =>
              cases bm with
              | true => cases htr
              | false =>
                obtain ⟨ha, hqm⟩ := htr
                refine ⟨(fun hb => nomatch hb), ?_⟩
                have h1 : A.Step (.running [] q₁ ([] ++ a :: μs'.reduceOption))
                    (.running ([] ++ []) qm μs'.reduceOption) :=
                  .read (by simp) ha hqm
                exact .head (by simpa [List.reduceOption] using h1) hst
            | none =>
              cases bm with
              | false =>
                obtain ⟨hτ, S, hEnd, hqm⟩ := htr
                refine ⟨(fun hb => nomatch hb), ?_⟩
                have hall : ∀ b ∈ μs'.reduceOption, b ∈ A.tau q₁ := fun b _ => by
                  rwa [Subsingleton.elim b default]
                have h1 : A.Step (.running [] q₁ μs'.reduceOption)
                    (.running [] qm ([] ++ μs'.reduceOption)) :=
                  .restart hall hEnd hqm
                exact .head (by simpa [List.reduceOption] using h1) hst
              | true =>
                simp only [unaryToEpsilonNA] at htr
                subst htr
                refine ⟨(fun hb => nomatch hb), ?_⟩
                simpa [List.reduceOption] using hst
          | true =>
            cases μ with
            | some a => cases htr
            | none =>
              cases bm with
              | false => cases htr
              | true =>
                obtain ⟨S, hEnd, hqm⟩ := htr
                have hnil := htrue rfl
                refine ⟨fun _ => by simpa [List.reduceOption] using hnil, ?_⟩
                rw [List.reduceOption_cons_of_none, hnil]
                exact .head (.restart (by simp) hEnd hqm) (by simpa [hnil] using hst)
      rw [← hred]
      exact (hsim (q₀, false) μs (qf, true) hmtr rfl hacc).2
    · rintro ⟨q₀, hq₀, hsteps⟩
      -- Lift an accepting computation of `A` (with `AcceptsOnlyEmpty`) into `unaryToEpsilonNA A`.
      have hlift : ∀ x q u, A.Steps (.running [] q₀ w) (.running x q u) →
          A.Steps (.running x q u) .accept →
          ∃ (qf : Q') (μs : List (Option α)),
            A.deltaEnd qf = .accept ∧ μs.reduceOption = u ∧
            (unaryToEpsilonNA A).MTr (q, false) μs (qf, true) := by
        intro x q u hreach hacc
        generalize hc : NrNFAwtl.Config.running x q u = c at hacc
        induction hacc using Relation.ReflTransGen.head_induction_on generalizing x q u with
        | refl => cases hc
        | head hstep hrest ih =>
          subst hc
          have hx : x = [] := unary_left_nil A hreach
          subst hx
          cases hstep with
          | @read _ q' _ u₁ v a hu ha hq' =>
            have hu₁ : u₁ = [] := by
              cases u₁ with
              | nil => rfl
              | cons b _ => exact False.elim (ha (Subsingleton.elim b a ▸ hu b List.mem_cons_self))
            subst hu₁
            have hreach' : A.Steps (.running [] q₀ w) (.running [] q' v) :=
              hreach.tail (by simpa using NrNFAwtl.Step.read hu ha hq')
            obtain ⟨qf, μs, hqf, hred, hmtr⟩ := ih [] q' v hreach' rfl
            refine ⟨qf, some a :: μs, hqf, by simp [List.reduceOption_cons_of_some, hred], ?_⟩
            exact .stepL (by exact ⟨ha, hq'⟩) hmtr
          | rejectLetter _ _ _ =>
            cases hrest using Relation.ReflTransGen.head_induction_on with
            | head hbad _ => exact False.elim (NrNFAwtl.not_step_reject hbad)
          | @restart _ q' _ _ S hw hEnd hq' =>
            have hreach' : A.Steps (.running [] q₀ w) (.running [] q' u) :=
              hreach.tail (by rw [← List.nil_append u]; exact NrNFAwtl.Step.restart hw hEnd hq')
            obtain ⟨qf, μs, hqf, hred, hmtr⟩ := ih [] q' u hreach' rfl
            cases u with
            | nil =>
              have htoTrue' : ∀ s₁ μs s₂, (unaryToEpsilonNA A).MTr s₁ μs s₂ →
                  μs.reduceOption = [] → s₂.2 = true →
                  ∃ μs', μs'.reduceOption = [] ∧ (unaryToEpsilonNA A).MTr (s₁.1, true) μs' s₂ := by
                intro s₁ μs s₂ hm hnil hs₂
                induction hm with
                | @refl s₁ =>
                  rcases s₁ with ⟨q₁, b₁⟩
                  cases b₁ with
                  | false => exact False.elim (Bool.noConfusion hs₂)
                  | true => exact ⟨[], rfl, .refl⟩
                | @stepL s₁ μ sm μs' s₂ htr _ ih' =>
                  cases μ with
                  | some a => simp [List.reduceOption] at hnil
                  | none =>
                    simp only [List.reduceOption_cons_of_none] at hnil
                    obtain ⟨μs'', hnil'', hrest''⟩ := ih' hnil hs₂
                    rcases s₁ with ⟨q₁, b₁⟩
                    rcases sm with ⟨qm, bm⟩
                    cases b₁ with
                    | false =>
                      cases bm with
                      | false =>
                        obtain ⟨_, S', hEnd', hqm⟩ := htr
                        exact ⟨none :: μs'', by simpa using hnil'',
                          .stepL (s2 := (qm, true)) ⟨S', hEnd', hqm⟩ hrest''⟩
                      | true =>
                        simp only [unaryToEpsilonNA] at htr
                        subst htr
                        exact ⟨μs'', hnil'', hrest''⟩
                    | true =>
                      cases bm with
                      | false => cases htr
                      | true =>
                        exact ⟨none :: μs'', by simpa using hnil'',
                          .stepL (s2 := (qm, true)) htr hrest''⟩
              obtain ⟨μs', hred', hmtr'⟩ := htoTrue' (q', false) μs (qf, true) hmtr hred rfl
              refine ⟨qf, none :: none :: μs', hqf,
                by rw [List.reduceOption_cons_of_none, List.reduceOption_cons_of_none, hred'], ?_⟩
              exact .stepL (s2 := (q, true)) rfl (.stepL (s2 := (q', true)) ⟨S, hEnd, hq'⟩ hmtr')
            | cons a v =>
              have hτ : (default : α) ∈ A.tau q :=
                Subsingleton.elim a default ▸ hw a List.mem_cons_self
              refine ⟨qf, none :: μs, hqf, by rw [List.reduceOption_cons_of_none, hred], ?_⟩
              exact .stepL (s2 := (q', false)) ⟨hτ, S, hEnd, hq'⟩ hmtr
          | acceptEnd hw hEnd =>
            have hnil := NrNFAwtl.acceptsOnlyEmpty_iff.mp hemp q₀ hq₀ w [] q u hreach
              (.acceptEnd hw hEnd)
            refine ⟨q, [none], hEnd, by simp [List.reduceOption_cons_of_none, hnil.2], ?_⟩
            exact .stepL (s2 := (q, true)) rfl .refl
          | rejectEnd _ _ =>
            cases hrest using Relation.ReflTransGen.head_induction_on with
            | head hbad _ => exact False.elim (NrNFAwtl.not_step_reject hbad)
      obtain ⟨qf, μs, hqf, hred, hmtr⟩ := hlift [] q₀ w .refl hsteps
      exact ⟨(q₀, false), ⟨hq₀, rfl⟩, (qf, true), ⟨rfl, hqf⟩, μs, hred, hmtr⟩
  · intro hreg
    exact inNrDFAwtl_subset_inNrNFAwtl (isRegular_subset_inNrDFAwtl hreg)

end Papers.arxiv_2208_14729
