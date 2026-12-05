module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "Quasi-deterministic 5' -> 3'
   Watson-Crick Automata", arXiv:2208.14730, https://arxiv.org/abs/2208.14730, DOI:
   https://doi.org/10.4204/EPTCS.367.11. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14730.Defs
public import Papers.arxiv_2208_14730.RegularRelation
import Mathlib.Data.Set.Finite.Basic

/-!
# Restricted-Variant Separation Witnesses (Corollary 3, Propositions 9–12, Corollary 6)

This module constructs explicit separating languages and proofs for the restricted variants of
quasi-deterministic sensing $5' \to 3'$ Watson-Crick automata in Sections 4.1 and 4.3 of
Benedek Nagy, *Quasi-deterministic $5' \to 3'$ Watson-Crick Automata* (`arXiv:2208.14730`):

- `exists_length_one_of_isAllFinal_isOneLimited` (`main.tex:569-571`): any all-final 1-limited
  (`qDF1`) sensing WK automaton accepting a nonempty word must accept a word of length `1`.
- **Corollary 3** (`main.tex:449-456`): `langEvenA` (`(aa)^*`) lies in `qDNS \ qDF1` (hence
  `qDNS \ qDN1`).
- **Propositions 9 & 11** (`pr:N1-F1`, `main.tex:545-558, 588-600`): `langBaStarOrAStar`
  (`b a^* + a^*`) lies in `qDF1 \ qDN`.
- **Proposition 10 & Corollary 6** (`main.tex:560-578`): `langEvenAnBn`
  (`{a^{2n} b^{2n}} ∪ {a^{2(n+1)} b^{2n}}`) lies in `qDFS \ qDF1`, and `langAnBn` lies in
  `qDN \ qDF1`.
- **Proposition 12** (`main.tex:603-616`): `langAaaAbStarBbbOrNil` (`{λ} ∪ aaa(ab)^*bbb`) lies
  in `qDF \ qDFS` (and `langAaaAbStarBbb` lies in `modEmptyClass qDF \ modEmptyClass qDFS`).
-/

public section

namespace Papers.arxiv_2208_14730

universe u v

/-! ### Fundamental length-1 property of all-final 1-limited (`qDF1`) automata -/

/-- **Section 4.3, length-1 property (`main.tex:569-571`)**:
If an all-final 1-limited (`F1` / `qDF1`) sensing $5' \to 3'$ WK automaton accepts a nonempty
word, then it accepts a word of length `1`. -/
theorem exists_length_one_of_isAllFinal_isOneLimited {T : Type u} {Q : Type v}
    (A : SensingWKAutomaton T Q) (hF : A.IsAllFinal) (h1 : A.IsOneLimited)
    {w : List T} (hw : w ∈ A.language) (hwNe : w ≠ []) :
    ∃ c : T, [c] ∈ A.language := by
  obtain ⟨qF, _, n, X, Y, htr, hwEq⟩ := (A.mem_language_iff_exists_trace w).mp hw
  cases htr with
  | nil _ => exact False.elim (hwNe hwEq)
  | @cons m _ q₁ _ x y Xr Yr hstep _ =>
    have hxy := (A.isOneLimited_iff.mp h1) A.start q₁ x y hstep
    have hacc : x ++ y ∈ A.language := by
      rw [A.mem_language_iff]
      refine ⟨q₁, A.isAllFinal_iff.mp hF ▸ Set.mem_univ q₁, ?_⟩
      exact Relation.ReflTransGen.single
        (SensingWKAutomaton.Step.mk (w' := []) hstep (by simp only [List.append_nil]))
    rcases hxy with ⟨hx, rfl⟩ | ⟨rfl, hy⟩
    · rcases List.length_eq_one_iff.mp hx with ⟨c, rfl⟩
      exact ⟨c, by simpa only [List.append_nil] using hacc⟩
    · rcases List.length_eq_one_iff.mp hy with ⟨c, rfl⟩
      exact ⟨c, by simpa only [List.nil_append] using hacc⟩

private lemma not_mem_qDF1Lang_modEmpty_of_no_length_one {T : Type u} {L : Language T}
    {w : List T} (hw : w ∈ L) (hwNe : w ≠ []) (hno1 : ∀ c : T, [c] ∉ L) :
    L ∉ modEmptyClass (qDF1Lang T) := by
  rw [mem_modEmptyClass_iff]
  rintro ⟨L', hL', heq⟩
  rw [mem_qDF1Lang_iff] at hL'
  rcases hL' with ⟨Q, _, A, hqdf1, rfl⟩
  obtain ⟨_, hF, h1⟩ := A.isQDF1_iff.mp hqdf1
  have hwA : w ∈ A.language := (langEquivModEmpty_iff.mp heq w hwNe).mp hw
  obtain ⟨c, hcA⟩ := exists_length_one_of_isAllFinal_isOneLimited A hF h1 hwA hwNe
  exact hno1 c ((langEquivModEmpty_iff.mp heq [c] (List.cons_ne_nil c [])).mpr hcA)

/-! ### Corollary 3 (`main.tex:449-456`): `(aa)^* ∈ qDNS \ qDN1` -/

/-- The language $(aa)^*$ of even-length strings over `{a}`. -/
def langEvenA {T : Type u} (a : T) : Language T :=
  {w : List T | ∃ n : ℕ, w = List.replicate (2 * n) a}

/-- $(aa)^*$ is accepted by a 1-state `qDNS` sensing $5' \to 3'$ WK automaton with a single
transition `(aa, λ)`. -/
theorem langEvenA_mem_qDNSLang {T : Type u} (a : T) : langEvenA a ∈ qDNSLang T := by
  classical
  let A : SensingWKAutomaton T Unit :=
    { start := ()
      accept := Set.univ
      step := fun _ u v ↦ if u = [a, a] ∧ v = [] then Set.univ else ∅
      finite_support := by
        refine (Set.finite_singleton ((), [a, a], [])).subset ?_
        rintro ⟨q, u, v⟩ hne
        cases q
        change Set.Nonempty (if u = [a, a] ∧ v = [] then (Set.univ : Set Unit) else ∅) at hne
        split_ifs at hne with h
        · rcases h with ⟨rfl, rfl⟩; rfl
        · exact False.elim (Set.not_nonempty_empty hne) }
  have hN : A.IsStateless := A.isStateless_iff.mpr ⟨fun q ↦ by cases q; rfl, rfl⟩
  have hS : A.IsSimple := by
    rw [A.isSimple_iff]
    intro _ _ u v hp
    dsimp only [A] at hp
    split_ifs at hp with h
    · exact Or.inr h.2
    · exact False.elim hp
  rw [mem_qDNSLang_iff]
  refine ⟨Unit, inferInstance, A,
    A.isQDNS_iff.mpr ⟨A.isQuasiDeterministic_of_isStateless hN, hN, hS⟩, ?_⟩
  ext w
  rw [A.mem_language_iff_exists_trace]
  constructor
  · rintro ⟨_, _, n, X, Y, htr, rfl⟩
    have hxy : ∀ {m : ℕ} {q₁ q₂ : Unit} {X' Y' : List T}, A.Trace m q₁ X' Y' q₂ →
        X' = List.replicate (2 * m) a ∧ Y' = [] := by
      intro m q₁ q₂ X' Y' h
      induction h with
      | nil _ => exact ⟨rfl, rfl⟩
      | @cons k _ _ _ x y Xr Yr hstep _ ih =>
        dsimp only [A] at hstep
        split_ifs at hstep with h1
        · rcases h1 with ⟨rfl, rfl⟩
          rcases ih with ⟨rfl, rfl⟩
          refine ⟨?_, rfl⟩
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
          rfl
        · exact False.elim hstep
    obtain ⟨rfl, rfl⟩ := hxy htr
    exact ⟨n, by simp only [List.append_nil]⟩
  · rintro ⟨n, rfl⟩
    refine ⟨(), Set.mem_univ (), n, List.replicate (2 * n) a, [], ?_, (List.append_nil _).symm⟩
    induction n with
    | zero => exact SensingWKAutomaton.Trace.nil ()
    | succ k ih =>
      have hst : () ∈ A.step () [a, a] [] := by
        simp only [A, and_self, ↓reduceIte, Set.mem_univ]
      have htr := SensingWKAutomaton.Trace.cons hst ih
      have hrep : [a, a] ++ List.replicate (2 * k) a = List.replicate (2 * (k + 1)) a := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
        rfl
      rw [hrep, List.append_nil] at htr
      exact htr

/-- $(aa)^*$ is not accepted by any `qDF1` (hence any `qDN1`) sensing $5' \to 3'$ WK automaton,
even modulo the empty word. -/
theorem langEvenA_not_mem_qDF1Lang_modEmpty {T : Type u} (a : T) :
    langEvenA a ∉ modEmptyClass (qDF1Lang T) :=
  not_mem_qDF1Lang_modEmpty_of_no_length_one (w := [a, a]) ⟨1, rfl⟩ (List.cons_ne_nil a [a])
    fun c ⟨n, hn⟩ ↦ by
      have hl := congrArg List.length hn
      simp only [List.length_singleton, List.length_replicate] at hl
      omega

/-- $(aa)^* \notin L(\mathrm{qDN1})$. -/
theorem langEvenA_not_mem_qDN1Lang {T : Type u} (a : T) : langEvenA a ∉ qDN1Lang T :=
  fun h ↦ langEvenA_not_mem_qDF1Lang_modEmpty a
    (mem_modEmptyClass_iff.mpr ⟨langEvenA a, qDN1Lang_subset_qDF1Lang T h,
      langEquivModEmpty_iff.mpr fun _ _ ↦ Iff.rfl⟩)

/-! ### Propositions 9 & 11 (`pr:N1-F1`, `main.tex:545-558, 588-600`): `ba^* + a^* ∈ qDF1 \ qDN` -/

/-- The regular language $ba^* + a^*$ of Propositions 9 and 11 (`pr:N1-F1`). -/
def langBaStarOrAStar {T : Type u} (a b : T) : Language T :=
  {w : List T | (∃ n : ℕ, w = b :: List.replicate n a) ∨ (∃ n : ℕ, w = List.replicate n a)}

/-- **Section 4.3, Proposition 9 (membership, `pr:N1-F1`, `main.tex:551-554`)**:
For `a ≠ b`, $ba^* + a^*$ is accepted by the 2-state `qDF1` sensing $5' \to 3'$ WK automaton
`({q, p}, q, {q, p}, δ)` with `{q} = δ(q, λ, a)` and `{p} = δ(q, λ, b)`. -/
theorem langBaStarOrAStar_mem_qDF1Lang {T : Type u} {a b : T} (hab : a ≠ b) :
    langBaStarOrAStar a b ∈ qDF1Lang T := by
  classical
  let A : SensingWKAutomaton T Bool :=
    { start := false
      accept := Set.univ
      step := fun s u v ↦ match s with
        | false =>
          if u = [] ∧ v = [a] then {false}
          else if u = [] ∧ v = [b] then {true}
          else ∅
        | true => ∅
      finite_support := by
        let S : Set (Bool × List T × List T) := {(false, [], [a]), (false, [], [b])}
        have hfin : S.Finite := Set.Finite.insert _ (Set.finite_singleton _)
        refine hfin.subset ?_
        rintro ⟨s, u, v⟩ hne
        cases s with
        | false =>
          change Set.Nonempty (if u = [] ∧ v = [a] then {false}
            else if u = [] ∧ v = [b] then {true} else ∅) at hne
          split_ifs at hne with h1 h2
          · rcases h1 with ⟨rfl, rfl⟩; exact Or.inl rfl
          · rcases h2 with ⟨rfl, rfl⟩; exact Or.inr rfl
          · exact False.elim (Set.not_nonempty_empty hne)
        | true => exact False.elim (Set.not_nonempty_empty hne) }
  have h1 : A.IsOneLimited := by
    rw [A.isOneLimited_iff]
    intro s s' u v hp
    cases s with
    | false =>
      dsimp only [A] at hp
      split_ifs at hp with h1 h2
      · rcases h1 with ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
      · rcases h2 with ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim hp
    | true => exact False.elim hp
  have hdet : A.IsDeterministic := by
    rw [A.isDeterministic_iff]
    intro s s₁ s₂ w w₁ w₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hw₁ hw₂
    cases s with
    | false =>
      dsimp only [A] at hp₁ hp₂
      split_ifs at hp₁ with h1a h1b <;> split_ifs at hp₂ with h2a h2b
      · rcases h1a with ⟨rfl, rfl⟩; rcases h2a with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, (Set.mem_singleton_iff.mp hp₁).trans (Set.mem_singleton_iff.mp hp₂).symm⟩
      · rcases h1a with ⟨rfl, rfl⟩; rcases h2b with ⟨rfl, rfl⟩
        have h := congrArg List.reverse (hw₁.symm.trans hw₂)
        simp only [List.nil_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.cons.injEq] at h
        exact False.elim (hab h.1)
      · exact False.elim hp₂
      · rcases h1b with ⟨rfl, rfl⟩; rcases h2a with ⟨rfl, rfl⟩
        have h := congrArg List.reverse (hw₁.symm.trans hw₂)
        simp only [List.nil_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.cons.injEq] at h
        exact False.elim (hab h.1.symm)
      · rcases h1b with ⟨rfl, rfl⟩; rcases h2b with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, (Set.mem_singleton_iff.mp hp₁).trans (Set.mem_singleton_iff.mp hp₂).symm⟩
      · exact False.elim hp₂
      · exact False.elim hp₁
      · exact False.elim hp₁
      · exact False.elim hp₁
    | true => exact False.elim hp₁
  have htr_true : ∀ {m : ℕ} {q₂ : Bool} {X Y : List T}, A.Trace m true X Y q₂ →
      X = [] ∧ Y = [] := by
    intro m q₂ X Y h
    generalize hq : true = q₁ at h
    cases h with
    | nil _ => exact ⟨rfl, rfl⟩
    | cons hstep _ =>
      subst hq
      exact False.elim hstep
  have htr_false : ∀ {m : ℕ} {q₂ : Bool} {X Y : List T}, A.Trace m false X Y q₂ →
      X = [] ∧ Y ∈ langBaStarOrAStar a b := by
    intro m q₂ X Y h
    generalize hq : false = q₁ at h
    induction h with
    | nil _ => exact ⟨rfl, Or.inr ⟨0, rfl⟩⟩
    | @cons k q q' q'' x y Xr Yr hstep hrest ih =>
      subst hq
      dsimp only [A] at hstep
      split_ifs at hstep with ha hb
      · rcases ha with ⟨rfl, rfl⟩
        have hq' : q' = false := hstep
        obtain ⟨rfl, hYr⟩ := ih hq'.symm
        refine ⟨rfl, ?_⟩
        rcases hYr with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · exact Or.inl ⟨n + 1, by rw [List.cons_append, List.replicate_succ']⟩
        · exact Or.inr ⟨n + 1, by rw [List.replicate_succ']⟩
      · rcases hb with ⟨rfl, rfl⟩
        have hq' : q' = true := hstep
        subst hq'
        obtain ⟨rfl, rfl⟩ := htr_true hrest
        exact ⟨rfl, Or.inl ⟨0, rfl⟩⟩
      · exact False.elim hstep
  rw [mem_qDF1Lang_iff]
  refine ⟨Bool, inferInstance, A,
    A.isQDF1_iff.mpr ⟨A.isQuasiDeterministic_of_isDeterministic hdet,
      A.isAllFinal_iff.mpr rfl, h1⟩, ?_⟩
  ext w
  rw [A.mem_language_iff_exists_trace]
  constructor
  · rintro ⟨qF, _, n, X, Y, htr, rfl⟩
    obtain ⟨rfl, hY⟩ := htr_false htr
    exact hY
  · intro hw
    have htr_a : ∀ n : ℕ, A.Trace n false [] (List.replicate n a) false := by
      intro n
      induction n with
      | zero => exact SensingWKAutomaton.Trace.nil false
      | succ k ih =>
        have hst : false ∈ A.step false [] [a] := by
          simp only [A, and_self, ↓reduceIte, Set.mem_singleton_iff]
        have h := SensingWKAutomaton.Trace.cons hst ih
        rw [List.nil_append, ← List.replicate_succ'] at h
        exact h
    rcases hw with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hstb : true ∈ A.step false [] [b] := by
        dsimp only [A]
        split_ifs with h1 h2
        · exact False.elim (hab (List.cons.inj h1.2).1.symm)
        · exact Set.mem_singleton _
        · exact False.elim (h2 ⟨rfl, rfl⟩)
      have htr := (htr_a n).trans (SensingWKAutomaton.Trace.single hstb)
      simp only [List.nil_append, List.singleton_append] at htr
      exact ⟨true, Set.mem_univ true, n + 1, [], b :: List.replicate n a, htr, rfl⟩
    · exact ⟨false, Set.mem_univ false, n, [], List.replicate n a, htr_a n, rfl⟩

/-- **Section 4.3, Proposition 9 & 11 (non-membership, `pr:N1-F1`, `main.tex:556-558`)**:
For `a ≠ b`, $ba^* + a^*$ is not accepted by any `qDN` (stateless) sensing $5' \to 3'$ WK
automaton, even modulo the empty word. -/
theorem langBaStarOrAStar_not_mem_qDNLang_modEmpty {T : Type u} {a b : T} (hab : a ≠ b) :
    langBaStarOrAStar a b ∉ modEmptyClass (qDNLang T) := by
  classical
  rw [mem_modEmptyClass_iff]
  rintro ⟨L, hL, heq⟩
  rw [mem_qDNLang_iff] at hL
  rcases hL with ⟨Q, _, A, hqdn, rfl⟩
  have hN := (A.isQDN_iff.mp hqdn).2
  have hN' := A.isStateless_iff.mp hN
  have hbA : [b] ∈ A.language :=
    (langEquivModEmpty_iff.mp heq [b] (List.cons_ne_nil b [])).mp (Or.inl ⟨0, rfl⟩)
  obtain ⟨qF, _, n, X, Y, htr, hbEq⟩ := (A.mem_language_iff_exists_trace [b]).mp hbA
  have hqF : qF = A.start := hN'.1 qF
  subst hqF
  have htr2 := htr.trans htr
  let w' := (X ++ X) ++ (Y ++ Y)
  have hw'A : w' ∈ A.language :=
    (A.mem_language_iff_exists_trace w').mpr
      ⟨A.start, hN'.2 ▸ Set.mem_univ A.start, _, _, _, htr2, rfl⟩
  have hcnt : List.count b w' = 2 := by
    have hcb : List.count b (X ++ Y) = 1 := by
      simp only [← hbEq, List.count_singleton, beq_self_eq_true, ↓reduceIte]
    dsimp only [w']
    simp only [List.count_append] at hcb ⊢
    omega
  have hw'Ne : w' ≠ [] := by
    intro h0
    rw [h0, List.count_nil] at hcnt
    omega
  rcases (langEquivModEmpty_iff.mp heq w' hw'Ne).mpr hw'A with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk] at hcnt
    simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_replicate, beq_iff_eq,
      hab] at hcnt
    omega
  · rw [hk] at hcnt
    simp only [List.count_replicate, beq_iff_eq, hab, ↓reduceIte] at hcnt
    omega

/-- Exact form of Proposition 9 & 11: for `a ≠ b`, $ba^* + a^* \notin L(\mathrm{qDN})$. -/
theorem langBaStarOrAStar_not_mem_qDNLang {T : Type u} {a b : T} (hab : a ≠ b) :
    langBaStarOrAStar a b ∉ qDNLang T :=
  fun h ↦ langBaStarOrAStar_not_mem_qDNLang_modEmpty hab
    (mem_modEmptyClass_iff.mpr ⟨langBaStarOrAStar a b, h,
      langEquivModEmpty_iff.mpr fun _ _ ↦ Iff.rfl⟩)

/-! ### Proposition 10 & Corollary 6 (`main.tex:560-578`): `qDFS \ qDF1` and `qDN \ qDF1` -/

/-- **Corollary 6 (`main.tex:574-578`)**: `{a^n b^n | n ≥ 0}` is not accepted by any `qDF1`
sensing $5' \to 3'$ WK automaton, even modulo the empty word (as it has no word of length `1`). -/
theorem langAnBn_not_mem_qDF1Lang_modEmpty {T : Type u} (a b : T) :
    langAnBn a b ∉ modEmptyClass (qDF1Lang T) :=
  not_mem_qDF1Lang_modEmpty_of_no_length_one (w := [a, b])
    ((mem_langAnBn_iff a b [a, b]).mpr ⟨1, rfl⟩) (List.cons_ne_nil a [b])
    fun c hc ↦ by
      obtain ⟨n, hn⟩ := (mem_langAnBn_iff a b [c]).mp hc
      have hl := congrArg List.length hn
      simp only [List.length_singleton, List.length_append, List.length_replicate] at hl
      omega

/-- Exact form: `{a^n b^n | n ≥ 0} ∉ L(qDF1)`. -/
theorem langAnBn_not_mem_qDF1Lang {T : Type u} (a b : T) : langAnBn a b ∉ qDF1Lang T :=
  fun h ↦ langAnBn_not_mem_qDF1Lang_modEmpty a b
    (mem_modEmptyClass_iff.mpr ⟨langAnBn a b, h, langEquivModEmpty_iff.mpr fun _ _ ↦ Iff.rfl⟩)

/-- The language $\{a^{2n} b^{2n} \mid n \ge 0\} \cup \{a^{2(n+1)} b^{2n} \mid n \ge 0\}$ of
Proposition 10 (`main.tex:567`). -/
def langEvenAnBn {T : Type u} (a b : T) : Language T :=
  {w : List T | (∃ n : ℕ, w = List.replicate (2 * n) a ++ List.replicate (2 * n) b) ∨
    (∃ n : ℕ, w = List.replicate (2 * (n + 1)) a ++ List.replicate (2 * n) b)}

/-- **Section 4.3, Proposition 10 (membership, `main.tex:566-567`)**:
`langEvenAnBn a b` is accepted by the 2-state `qDFS` sensing $5' \to 3'$ WK automaton
`({q, p}, q, {q, p}, δ)` with `{p} = δ(q, aa, λ)` and `{q} = δ(p, λ, bb)`. -/
theorem langEvenAnBn_mem_qDFSLang {T : Type u} (a b : T) :
    langEvenAnBn a b ∈ qDFSLang T := by
  classical
  let A : SensingWKAutomaton T Bool :=
    { start := false
      accept := Set.univ
      step := fun s u v ↦ match s with
        | false => if u = [a, a] ∧ v = [] then {true} else ∅
        | true => if u = [] ∧ v = [b, b] then {false} else ∅
      finite_support := by
        let S : Set (Bool × List T × List T) := {(false, [a, a], []), (true, [], [b, b])}
        have hfin : S.Finite := Set.Finite.insert _ (Set.finite_singleton _)
        refine hfin.subset ?_
        rintro ⟨s, u, v⟩ hne
        cases s with
        | false =>
          change Set.Nonempty (if u = [a, a] ∧ v = [] then {true} else ∅) at hne
          split_ifs at hne with h
          · rcases h with ⟨rfl, rfl⟩; exact Or.inl rfl
          · exact False.elim (Set.not_nonempty_empty hne)
        | true =>
          change Set.Nonempty (if u = [] ∧ v = [b, b] then {false} else ∅) at hne
          split_ifs at hne with h
          · rcases h with ⟨rfl, rfl⟩; exact Or.inr rfl
          · exact False.elim (Set.not_nonempty_empty hne) }
  have hS : A.IsSimple := by
    rw [A.isSimple_iff]
    intro s _ u v hp
    cases s with
    | false =>
      dsimp only [A] at hp
      split_ifs at hp with h
      · exact Or.inr h.2
      · exact False.elim hp
    | true =>
      dsimp only [A] at hp
      split_ifs at hp with h
      · exact Or.inl h.1
      · exact False.elim hp
  have hsd : A.IsStateDeterministic := by
    rw [A.isStateDeterministic_iff]
    intro s q₁ q₂ _ _ _ _ hp₁ hp₂
    cases s with
    | false =>
      dsimp only [A] at hp₁ hp₂
      split_ifs at hp₁ <;> split_ifs at hp₂
      · exact (Set.mem_singleton_iff.mp hp₁).trans (Set.mem_singleton_iff.mp hp₂).symm
      · exact False.elim hp₂
      · exact False.elim hp₁
      · exact False.elim hp₁
    | true =>
      dsimp only [A] at hp₁ hp₂
      split_ifs at hp₁ <;> split_ifs at hp₂
      · exact (Set.mem_singleton_iff.mp hp₁).trans (Set.mem_singleton_iff.mp hp₂).symm
      · exact False.elim hp₂
      · exact False.elim hp₁
      · exact False.elim hp₁
  have htr_fwd : ∀ {m : ℕ} {q₁ q₂ : Bool} {X Y : List T}, A.Trace m q₁ X Y q₂ →
      (q₁ = false → ∃ n : ℕ,
        (X = List.replicate (2 * n) a ∧ Y = List.replicate (2 * n) b) ∨
        (X = List.replicate (2 * (n + 1)) a ∧ Y = List.replicate (2 * n) b)) ∧
      (q₁ = true → ∃ n : ℕ,
        (X = List.replicate (2 * n) a ∧ Y = List.replicate (2 * n) b) ∨
        (X = List.replicate (2 * n) a ∧ Y = List.replicate (2 * (n + 1)) b)) := by
    intro m q₁ q₂ X Y h
    induction h with
    | nil q =>
      exact ⟨fun _ ↦ ⟨0, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ ⟨0, Or.inl ⟨rfl, rfl⟩⟩⟩
    | @cons k q q' q'' x y Xr Yr hstep _ ih =>
      constructor
      · rintro rfl
        dsimp only [A] at hstep
        split_ifs at hstep with h1
        · rcases h1 with ⟨rfl, rfl⟩
          have hq' : q' = true := hstep
          obtain ⟨n, hcase⟩ := ih.2 hq'
          have haa : [a, a] ++ List.replicate (2 * n) a = List.replicate (2 * (n + 1)) a := by
            rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, List.replicate_succ,
              List.replicate_succ]
            rfl
          rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨n, Or.inr ⟨haa, by simp only [List.append_nil]⟩⟩
          · exact ⟨n + 1, Or.inl ⟨haa, by simp only [List.append_nil]⟩⟩
        · exact False.elim hstep
      · rintro rfl
        dsimp only [A] at hstep
        split_ifs at hstep with h1
        · rcases h1 with ⟨rfl, rfl⟩
          have hq' : q' = false := hstep
          obtain ⟨n, hcase⟩ := ih.1 hq'
          have hbb : List.replicate (2 * n) b ++ [b, b] = List.replicate (2 * (n + 1)) b := by
            rw [show ([b, b] : List T) = [b] ++ [b] from rfl, ← List.append_assoc,
              ← List.replicate_succ', ← List.replicate_succ']
            have : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
            rw [this]
          rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨n, Or.inr ⟨by simp only [List.nil_append], hbb⟩⟩
          · exact ⟨n + 1, Or.inl ⟨by simp only [List.nil_append], hbb⟩⟩
        · exact False.elim hstep
  have htr_even : ∀ n : ℕ,
      A.Trace (2 * n) false (List.replicate (2 * n) a) (List.replicate (2 * n) b) false := by
    intro n
    induction n with
    | zero => exact SensingWKAutomaton.Trace.nil false
    | succ k ih =>
      have hst1 : true ∈ A.step false [a, a] [] := by
        simp only [A, and_self, ↓reduceIte, Set.mem_singleton_iff]
      have hst2 : false ∈ A.step true [] [b, b] := by
        simp only [A, and_self, ↓reduceIte, Set.mem_singleton_iff]
      have h := SensingWKAutomaton.Trace.cons hst1 (SensingWKAutomaton.Trace.cons hst2 ih)
      have haa : [a, a] ++ ([] ++ List.replicate (2 * k) a) = List.replicate (2 * (k + 1)) a := by
        rw [List.nil_append, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.replicate_succ,
          List.replicate_succ]
        rfl
      have hbb : (List.replicate (2 * k) b ++ [b, b]) ++ [] = List.replicate (2 * (k + 1)) b := by
        rw [List.append_nil, show ([b, b] : List T) = [b] ++ [b] from rfl, ← List.append_assoc,
          ← List.replicate_succ', ← List.replicate_succ']
        have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [this]
      rw [haa, hbb, show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at h
      exact h
  rw [mem_qDFSLang_iff]
  refine ⟨Bool, inferInstance, A,
    A.isQDFS_iff.mpr ⟨A.isQuasiDeterministic_of_isStateDeterministic hsd,
      A.isAllFinal_iff.mpr rfl, hS⟩, ?_⟩
  ext w
  rw [A.mem_language_iff_exists_trace]
  constructor
  · rintro ⟨qF, _, m, X, Y, htr, rfl⟩
    obtain ⟨n, hcase⟩ := (htr_fwd htr).1 rfl
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr ⟨n, rfl⟩
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨false, Set.mem_univ false, 2 * n, List.replicate (2 * n) a,
        List.replicate (2 * n) b, htr_even n, rfl⟩
    · have hst1 : true ∈ A.step false [a, a] [] := by
        simp only [A, and_self, ↓reduceIte, Set.mem_singleton_iff]
      have h := (htr_even n).trans (SensingWKAutomaton.Trace.single hst1)
      have haa : List.replicate (2 * n) a ++ [a, a] = List.replicate (2 * (n + 1)) a := by
        rw [show ([a, a] : List T) = [a] ++ [a] from rfl, ← List.append_assoc,
          ← List.replicate_succ', ← List.replicate_succ']
        have : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
        rw [this]
      rw [haa, List.nil_append] at h
      exact ⟨true, Set.mem_univ true, 2 * n + 1, List.replicate (2 * (n + 1)) a,
        List.replicate (2 * n) b, h, rfl⟩

/-- **Section 4.3, Proposition 10 (non-membership, `main.tex:569-572`)**:
`langEvenAnBn a b` is not accepted by any `qDF1` sensing $5' \to 3'$ WK automaton, even modulo
the empty word. -/
theorem langEvenAnBn_not_mem_qDF1Lang_modEmpty {T : Type u} (a b : T) :
    langEvenAnBn a b ∉ modEmptyClass (qDF1Lang T) :=
  not_mem_qDF1Lang_modEmpty_of_no_length_one (w := [a, a]) (Or.inr ⟨0, rfl⟩)
    (List.cons_ne_nil a [a]) fun c hc ↦ by
      rcases hc with ⟨n, hn⟩ | ⟨n, hn⟩
      · have hl := congrArg List.length hn
        simp only [List.length_singleton, List.length_append, List.length_replicate] at hl
        omega
      · have hl := congrArg List.length hn
        simp only [List.length_singleton, List.length_append, List.length_replicate] at hl
        omega

/-- Exact form of Proposition 10: `langEvenAnBn a b ∉ L(qDF1)`. -/
theorem langEvenAnBn_not_mem_qDF1Lang {T : Type u} (a b : T) :
    langEvenAnBn a b ∉ qDF1Lang T :=
  fun h ↦ langEvenAnBn_not_mem_qDF1Lang_modEmpty a b
    (mem_modEmptyClass_iff.mpr ⟨langEvenAnBn a b, h,
      langEquivModEmpty_iff.mpr fun _ _ ↦ Iff.rfl⟩)

/-! ### Proposition 12 (`main.tex:603-616`): `aaa(ab)^*bbb ∈ qDF \ qDFS` -/

/-- The language $aaa(ab)^*bbb$ of Proposition 12 (`main.tex:609`). -/
def langAaaAbStarBbb {T : Type u} (a b : T) : Language T :=
  {w : List T | ∃ n : ℕ, w = [a, a, a] ++ (List.replicate n [a, b]).flatten ++ [b, b, b]}

/-- The language $\{\lambda\} \cup aaa(ab)^*bbb$, which is the exact language accepted by the
2-state `qDF` automaton of Proposition 12 (`main.tex:611`) and coincides with
`langAaaAbStarBbb a b` modulo the empty word. -/
def langAaaAbStarBbbOrNil {T : Type u} (a b : T) : Language T :=
  insert [] (langAaaAbStarBbb a b)

/-- **Section 4.3, Proposition 12 (membership, `main.tex:610-612`)**:
The 2-state `qDF` sensing $5' \to 3'$ WK automaton `({q, p}, q, {q, p}, δ)` with
`{p} = δ(q, aaa, bbb)` and `{p} = δ(p, ab, λ)` accepts `langAaaAbStarBbbOrNil a b`. -/
theorem langAaaAbStarBbbOrNil_mem_qDFLang {T : Type u} (a b : T) :
    langAaaAbStarBbbOrNil a b ∈ qDFLang T := by
  classical
  let A : SensingWKAutomaton T Bool :=
    { start := false
      accept := Set.univ
      step := fun s u v ↦ match s with
        | false => if u = [a, a, a] ∧ v = [b, b, b] then {true} else ∅
        | true => if u = [a, b] ∧ v = [] then {true} else ∅
      finite_support := by
        let S : Set (Bool × List T × List T) :=
          {(false, [a, a, a], [b, b, b]), (true, [a, b], [])}
        have hfin : S.Finite := Set.Finite.insert _ (Set.finite_singleton _)
        refine hfin.subset ?_
        rintro ⟨s, u, v⟩ hne
        cases s with
        | false =>
          change Set.Nonempty
            (if u = [a, a, a] ∧ v = [b, b, b] then {true} else ∅) at hne
          split_ifs at hne with h
          · rcases h with ⟨rfl, rfl⟩; exact Or.inl rfl
          · exact False.elim (Set.not_nonempty_empty hne)
        | true =>
          change Set.Nonempty (if u = [a, b] ∧ v = [] then {true} else ∅) at hne
          split_ifs at hne with h
          · rcases h with ⟨rfl, rfl⟩; exact Or.inr rfl
          · exact False.elim (Set.not_nonempty_empty hne) }
  have hsd : A.IsStateDeterministic := by
    rw [A.isStateDeterministic_iff]
    intro s q₁ q₂ _ _ _ _ hp₁ hp₂
    cases s with
    | false =>
      dsimp only [A] at hp₁ hp₂
      split_ifs at hp₁ <;> split_ifs at hp₂
      · exact (Set.mem_singleton_iff.mp hp₁).trans (Set.mem_singleton_iff.mp hp₂).symm
      · exact False.elim hp₂
      · exact False.elim hp₁
      · exact False.elim hp₁
    | true =>
      dsimp only [A] at hp₁ hp₂
      split_ifs at hp₁ <;> split_ifs at hp₂
      · exact (Set.mem_singleton_iff.mp hp₁).trans (Set.mem_singleton_iff.mp hp₂).symm
      · exact False.elim hp₂
      · exact False.elim hp₁
      · exact False.elim hp₁
  have htr_true : ∀ {m : ℕ} {q₂ : Bool} {X Y : List T}, A.Trace m true X Y q₂ →
      X = (List.replicate m [a, b]).flatten ∧ Y = [] := by
    intro m q₂ X Y h
    generalize hq : true = q₁ at h
    induction h with
    | nil _ => exact ⟨rfl, rfl⟩
    | @cons k q q' q'' x y Xr Yr hstep _ ih =>
      subst hq
      dsimp only [A] at hstep
      split_ifs at hstep with h1
      · rcases h1 with ⟨rfl, rfl⟩
        have hq' : q' = true := hstep
        obtain ⟨rfl, rfl⟩ := ih hq'.symm
        exact ⟨by rw [List.replicate_succ, List.flatten_cons], rfl⟩
      · exact False.elim hstep
  rw [mem_qDFLang_iff]
  refine ⟨Bool, inferInstance, A,
    A.isQDF_iff.mpr ⟨A.isQuasiDeterministic_of_isStateDeterministic hsd,
      A.isAllFinal_iff.mpr rfl⟩, ?_⟩
  ext w
  rw [A.mem_language_iff_exists_trace]
  constructor
  · rintro ⟨qF, _, m, X, Y, htr, rfl⟩
    cases htr with
    | nil _ => exact Or.inl rfl
    | @cons k _ q₁ _ x y Xr Yr hstep hrest =>
      dsimp only [A] at hstep
      split_ifs at hstep with h1
      · rcases h1 with ⟨rfl, rfl⟩
        have hq₁ : q₁ = true := hstep
        subst hq₁
        obtain ⟨rfl, rfl⟩ := htr_true hrest
        exact Or.inr ⟨k, by simp only [List.nil_append, List.append_assoc]⟩
      · exact False.elim hstep
  · rintro (rfl | ⟨n, rfl⟩)
    · exact ⟨false, Set.mem_univ false, 0, [], [], SensingWKAutomaton.Trace.nil false, rfl⟩
    · have hloop : ∀ m : ℕ, A.Trace m true (List.replicate m [a, b]).flatten [] true := by
        intro m
        induction m with
        | zero => exact SensingWKAutomaton.Trace.nil true
        | succ k ih =>
          have hst : true ∈ A.step true [a, b] [] := by
            simp only [A, and_self, ↓reduceIte, Set.mem_singleton_iff]
          have h := SensingWKAutomaton.Trace.cons hst ih
          rw [List.append_nil, ← List.flatten_cons, ← List.replicate_succ] at h
          exact h
      have hst0 : true ∈ A.step false [a, a, a] [b, b, b] := by
        simp only [A, and_self, ↓reduceIte, Set.mem_singleton_iff]
      refine ⟨true, Set.mem_univ true, n + 1, [a, a, a] ++ (List.replicate n [a, b]).flatten,
        [b, b, b], ?_, by simp only [List.append_assoc]⟩
      simpa only [List.nil_append] using SensingWKAutomaton.Trace.cons hst0 (hloop n)

/-- Modulo the empty word, $aaa(ab)^*bbb \in L(\mathrm{qDF})$. -/
theorem langAaaAbStarBbb_mem_modEmpty_qDFLang {T : Type u} (a b : T) :
    langAaaAbStarBbb a b ∈ modEmptyClass (qDFLang T) := by
  rw [mem_modEmptyClass_iff]
  refine ⟨langAaaAbStarBbbOrNil a b, langAaaAbStarBbbOrNil_mem_qDFLang a b, ?_⟩
  rw [langEquivModEmpty_iff]
  intro w hw
  constructor
  · exact Or.inr
  · rintro (rfl | h)
    · exact False.elim (hw rfl)
    · exact h

private theorem length_flatten_replicate_pair {T : Type u} (a b : T) (r : ℕ) :
    (List.replicate r [a, b]).flatten.length = 2 * r := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem getElem?_flatten_replicate_pair {T : Type u} (a b : T) :
    ∀ (r i : ℕ), i < 2 * r →
      (i % 2 = 0 → (List.replicate r [a, b]).flatten[i]? = some a) ∧
      (i % 2 = 1 → (List.replicate r [a, b]).flatten[i]? = some b)
  | 0, _, hi => by omega
  | r + 1, i, hi => by
    rw [List.replicate_succ, List.flatten_cons]
    change (i % 2 = 0 → (a :: b :: (List.replicate r [a, b]).flatten)[i]? = some a) ∧
      (i % 2 = 1 → (a :: b :: (List.replicate r [a, b]).flatten)[i]? = some b)
    match i with
    | 0 => exact ⟨fun _ ↦ rfl, fun h ↦ by omega⟩
    | 1 => exact ⟨fun h ↦ by omega, fun _ ↦ rfl⟩
    | j + 2 =>
      have ih := getElem?_flatten_replicate_pair a b r j (by omega)
      refine ⟨fun h ↦ ih.1 (by omega), fun h ↦ ih.2 (by omega)⟩

/-- **Section 4.3, Proposition 12 (non-membership, `main.tex:613-616`)**:
For `a ≠ b`, $aaa(ab)^*bbb$ is not accepted by any `qDFS` sensing $5' \to 3'$ WK automaton,
even modulo the empty word. -/
theorem langAaaAbStarBbb_not_mem_qDFSLang_modEmpty {T : Type u} {a b : T} (hab : a ≠ b) :
    langAaaAbStarBbb a b ∉ modEmptyClass (qDFSLang T) := by
  rw [mem_modEmptyClass_iff]
  rintro ⟨L, hL, heq⟩
  rw [mem_qDFSLang_iff] at hL
  rcases hL with ⟨Q, _, A, hqdfs, rfl⟩
  obtain ⟨_, hF, hS⟩ := A.isQDFS_iff.mp hqdfs
  let k := A.maxReadLen
  let n := k + 1
  let w := [a, a, a] ++ (List.replicate n [a, b]).flatten ++ [b, b, b]
  have hwLen : w.length = 2 * n + 6 := by
    simp only [w, List.length_append, length_flatten_replicate_pair, List.length_cons,
      List.length_nil]
    omega
  have hwNe : w ≠ [] := by
    intro h0
    rw [h0, List.length_nil] at hwLen
    omega
  have hwA : w ∈ A.language := (langEquivModEmpty_iff.mp heq w hwNe).mp ⟨n, rfl⟩
  obtain ⟨x, y, q₁, hxyNe, hpref, hsuff, hxlen, hylen, ⟨q₀, hstep⟩, hxyA⟩ :=
    exists_first_nonempty_step_of_isAllFinal A hF hwA hwNe
  rcases (A.isSimple_iff.mp hS) q₀ q₁ x y hstep with rfl | rfl
  · -- Right head read `y`: `y` is a nonempty suffix of `w` of length `≤ k`, hence `y ∈ L`
    have hyNe : y ≠ [] := by
      rcases hxyNe with h1 | h2
      · exact False.elim (h1 rfl)
      · exact h2
    have hyA : y ∈ A.language := by simpa only [List.nil_append] using hxyA
    obtain ⟨m, hm⟩ := (langEquivModEmpty_iff.mp heq y hyNe).mpr hyA
    have hyLen : y.length = 2 * m + 6 := by
      rw [hm]
      simp only [List.length_append, length_flatten_replicate_pair, List.length_cons,
        List.length_nil]
      omega
    have hmn : m < n := by omega
    rcases hsuff with ⟨t, htw⟩
    have htLen : t.length = 2 * (n - m) := by
      have hl := congrArg List.length htw
      rw [List.length_append, hwLen, hyLen] at hl
      omega
    -- Compare at index `t.length + 2` in `w = t ++ y`
    have hget_y : w[t.length + 2]? = some a := by
      rw [← htw, List.getElem?_append_right (by omega)]
      have hsub : t.length + 2 - t.length = 2 := by omega
      rw [hsub, hm]
      rfl
    have hget_w : w[t.length + 2]? = some b := by
      dsimp only [w]
      have h3 : ([a, a, a] : List T).length ≤ t.length + 2 := by
        simp only [List.length_cons, List.length_nil]
        omega
      rw [List.append_assoc, List.getElem?_append_right h3]
      simp only [List.length_cons, List.length_nil]
      rw [List.getElem?_append_left (by rw [length_flatten_replicate_pair]; omega)]
      exact (getElem?_flatten_replicate_pair a b n (t.length + 2 - 3) (by omega)).2 (by omega)
    rw [hget_y] at hget_w
    exact hab (Option.some.inj hget_w)
  · -- Left head read `x`: `x` is a nonempty prefix of `w` of length `≤ k`, hence `x ∈ L`
    have hxNe : x ≠ [] := by
      rcases hxyNe with h1 | h2
      · exact h1
      · exact False.elim (h2 rfl)
    have hxA : x ∈ A.language := by simpa only [List.append_nil] using hxyA
    obtain ⟨m, hm⟩ := (langEquivModEmpty_iff.mp heq x hxNe).mpr hxA
    have hxLen : x.length = 2 * m + 6 := by
      rw [hm]
      simp only [List.length_append, length_flatten_replicate_pair, List.length_cons,
        List.length_nil]
      omega
    have hmn : m < n := by omega
    rcases hpref with ⟨t, hxt⟩
    -- Compare at index `2 * m + 3` in `w = x ++ t`
    have hget_x : w[2 * m + 3]? = some b := by
      have hprefLen : ([a, a, a] ++ (List.replicate m [a, b]).flatten).length ≤ 2 * m + 3 := by
        simp only [List.length_append, length_flatten_replicate_pair, List.length_cons,
          List.length_nil]
        omega
      rw [← hxt, List.getElem?_append_left (by omega), hm, List.getElem?_append_right hprefLen]
      have hsub : 2 * m + 3 - ([a, a, a] ++ (List.replicate m [a, b]).flatten).length = 0 := by
        simp only [List.length_append, length_flatten_replicate_pair, List.length_cons,
          List.length_nil]
        omega
      rw [hsub]
      rfl
    have hget_w : w[2 * m + 3]? = some a := by
      dsimp only [w]
      have h3 : ([a, a, a] : List T).length ≤ 2 * m + 3 := by
        simp only [List.length_cons, List.length_nil]
        omega
      rw [List.append_assoc, List.getElem?_append_right h3]
      simp only [List.length_cons, List.length_nil]
      rw [List.getElem?_append_left (by rw [length_flatten_replicate_pair]; omega)]
      exact (getElem?_flatten_replicate_pair a b n (2 * m + 3 - 3) (by omega)).1 (by omega)
    rw [hget_x] at hget_w
    exact hab.symm (Option.some.inj hget_w)

/-- Exact form of Proposition 12: for `a ≠ b`,
`langAaaAbStarBbbOrNil a b ∉ L(qDFS)`. -/
theorem langAaaAbStarBbbOrNil_not_mem_qDFSLang {T : Type u} {a b : T} (hab : a ≠ b) :
    langAaaAbStarBbbOrNil a b ∉ qDFSLang T := by
  intro h
  apply langAaaAbStarBbb_not_mem_qDFSLang_modEmpty hab
  rw [mem_modEmptyClass_iff]
  refine ⟨langAaaAbStarBbbOrNil a b, h, ?_⟩
  rw [langEquivModEmpty_iff]
  intro w hw
  constructor
  · exact Or.inr
  · rintro (rfl | h')
    · exact False.elim (hw rfl)
    · exact h'

end Papers.arxiv_2208_14730
