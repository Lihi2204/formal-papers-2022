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

import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Relations Between Regular Languages and Quasi-Deterministic Sensing WK Automata

This module formalizes Section 4.2 ("Relation to regular languages") of Benedek Nagy,
*Quasi-deterministic $5' \to 3'$ Watson-Crick Automata* (`arXiv:2208.14730`), reusing
`Mathlib.Computability.DFA` (`DFA.pumping_lemma`, `Language.IsRegular`) and
`Cslib.Computability.Languages.RegularLanguage` (`IsRegular.{zero, one, char, add, mul, kstar}`).

## Main definitions

* `langAnBn`: the non-regular language $\{a^n b^n \mid n \ge 0\}$ (Example 4, `ex-ab`).
* `langPalindromes`: palindromes over $\{a, b\}$ (Proposition 8, `1>REG`).
* `langBab`: the regular language $b^* a b^*$ (Lemma 2, `lm-bab`, and Proposition 13).

## Main results

* `qDNS_language_eq_kstar_mul_kstar` and `qDNSLang_subset_regLang`: Section 4.2, Proposition 7
  (inclusion and $V^* U^*$ characterization).
* `langAnBn_mem_qDNLang`, `langAnBn_not_isRegular_modEmpty`: Example 4 (`ex-ab`).
* `regLang_subset_qD1Lang`, `langPalindromes_mem_qDF1Lang`,
  `langPalindromes_not_isRegular_modEmpty`: Section 4.2, Proposition 8 (`1>REG`).
* `langBab_isRegular`, `langBab_mem_qD1Lang`, `langBab_not_mem_qDFLang_modEmpty`:
  Section 4.2, Lemma 2 (`lm-bab`).
-/

public section

namespace Papers.arxiv_2208_14730

open scoped Computability

universe u v

/-! ### Reusable regular-language closure helpers via Cslib -/

/-- Every singleton language `{w}` is regular. -/
theorem isRegular_singleton {T : Type u} (w : List T) : ({w} : Language T).IsRegular := by
  induction w with
  | nil =>
    have h1 : ({[]} : Language T) = 1 := by
      ext x
      rw [Language.mem_one]
      exact Iff.rfl
    rw [h1]
    exact Cslib.Language.IsRegular.one
  | cons a u ih =>
    have hmul : ({a :: u} : Language T) = {[a]} * {u} := by
      ext x
      simp only [Language.mem_mul]
      constructor
      · rintro rfl
        exact ⟨[a], rfl, u, rfl, rfl⟩
      · rintro ⟨_, rfl, _, rfl, rfl⟩
        rfl
    rw [hmul]
    exact Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.char a) ih

/-- Every finite language is regular. -/
theorem isRegular_of_finite {T : Type u} {L : Language T} (hL : L.Finite) : L.IsRegular := by
  classical
  refine Set.Finite.induction_on L hL ?_ ?_
  · exact Cslib.Language.IsRegular.zero
  · intro w s _ _ ih
    let sL : Language T := s
    have hadd : (insert w s : Set (List T)) = ({w} : Language T) + sL := by
      ext x
      exact Iff.rfl
    rw [hadd]
    exact Cslib.Language.IsRegular.add (isRegular_singleton w) ih

/-- The language `{a}∗` of all repetitions `List.replicate n a`. -/
theorem mem_kstar_singleton_char_iff {T : Type u} (a : T) (w : List T) :
    w ∈ ({[a]} : Language T)∗ ↔ ∃ n : ℕ, w = List.replicate n a := by
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    refine ⟨L.length, ?_⟩
    induction L with
    | nil => rfl
    | cons x xs ih =>
      have hx : x = [a] := hL x List.mem_cons_self
      subst hx
      rw [List.flatten_cons, List.length_cons, List.replicate_succ, List.singleton_append]
      exact congrArg (a :: ·) (ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))
  · rintro ⟨n, rfl⟩
    refine ⟨List.replicate n [a], ?_, ?_⟩
    · induction n with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.singleton_append, ih]
    · intro y hy
      exact Set.mem_singleton_iff.mpr (List.eq_of_mem_replicate hy)

private theorem mem_kstar_append_mem {T : Type u} {L : Language T} {w x : List T}
    (hw : w ∈ L∗) (hx : x ∈ L) : w ++ x ∈ L∗ := by
  rw [Language.mem_kstar] at hw ⊢
  rcases hw with ⟨l, rfl, hl⟩
  refine ⟨l ++ [x], by simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil], fun y hy ↦ ?_⟩
  rcases List.mem_append.mp hy with h1 | h2
  · exact hl y h1
  · exact List.mem_singleton.mp h2 ▸ hx

private theorem mem_append_kstar_mem {T : Type u} {L : Language T} {x w : List T}
    (hx : x ∈ L) (hw : w ∈ L∗) : x ++ w ∈ L∗ := by
  rw [Language.mem_kstar] at hw ⊢
  rcases hw with ⟨l, rfl, hl⟩
  refine ⟨x :: l, rfl, fun y hy ↦ ?_⟩
  rcases List.mem_cons.mp hy with rfl | h2
  · exact hx
  · exact hl y h2

/-! ### Proposition 7 (`main.tex:476-485`): `qDNS ⊆ REG` -/

/-- **Section 4.2, Proposition 7 (structural characterization, `main.tex:480-482`)**:
Every stateless simple (`qDNS` / `NS`) sensing $5' \to 3'$ WK automaton accepts a language of the
form $V^* U^*$ where $V$ and $U$ are the finite sets of strings read by the left and right heads. -/
theorem qDNS_language_eq_kstar_mul_kstar {T : Type u} {Q : Type v}
    (A : SensingWKAutomaton T Q) (hN : A.IsStateless) (hS : A.IsSimple) :
    ∃ (V U : Language T), V.Finite ∧ U.Finite ∧ A.language = V∗ * U∗ := by
  classical
  have hN' := A.isStateless_iff.mp hN
  have hS' := A.isSimple_iff.mp hS
  let LV : Language T := {u : List T | A.start ∈ A.step A.start u []}
  let LU : Language T := {v : List T | A.start ∈ A.step A.start [] v}
  have hVfin : LV.Finite := by
    have himg := A.finite_support.image (fun t : Q × List T × List T ↦ t.2.1)
    refine himg.subset ?_
    intro u hu
    exact ⟨(A.start, u, []), ⟨A.start, hu⟩, rfl⟩
  have hUfin : LU.Finite := by
    have himg := A.finite_support.image (fun t : Q × List T × List T ↦ t.2.2)
    refine himg.subset ?_
    intro v hv
    exact ⟨(A.start, [], v), ⟨A.start, hv⟩, rfl⟩
  refine ⟨LV, LU, hVfin, hUfin, ?_⟩
  ext w
  rw [A.mem_language_iff_exists_trace, Language.mem_mul]
  constructor
  · rintro ⟨qF, _, n, X, Y, htr, rfl⟩
    have htr' : ∀ {m : ℕ} {q₁ q₂ : Q} {X' Y' : List T}, A.Trace m q₁ X' Y' q₂ →
        X' ∈ LV∗ ∧ Y' ∈ LU∗ := by
      intro m q₁ q₂ X' Y' h
      induction h with
      | nil _ => exact ⟨Language.nil_mem_kstar _, Language.nil_mem_kstar _⟩
      | @cons k q q' q'' x y Xr Yr hstep _ ih =>
        have hq : q = A.start := hN'.1 q
        have hq' : q' = A.start := hN'.1 q'
        subst hq hq'
        rcases hS' A.start A.start x y hstep with rfl | rfl
        · refine ⟨by simpa only [List.nil_append] using ih.1, ?_⟩
          exact mem_kstar_append_mem ih.2 hstep
        · refine ⟨?_, by simpa only [List.append_nil] using ih.2⟩
          exact mem_append_kstar_mem hstep ih.1
    obtain ⟨hX, hY⟩ := htr' htr
    exact ⟨X, hX, Y, hY, rfl⟩
  · rintro ⟨X, hX, Y, hY, rfl⟩
    rw [Language.mem_kstar] at hX hY
    rcases hX with ⟨LX, rfl, hLX⟩
    rcases hY with ⟨LY, rfl, hLY⟩
    have htrX : ∃ nX, A.Trace nX A.start LX.flatten [] A.start := by
      induction LX with
      | nil => exact ⟨0, SensingWKAutomaton.Trace.nil A.start⟩
      | cons u us ih =>
        have hu : A.start ∈ A.step A.start u [] := hLX u List.mem_cons_self
        obtain ⟨n', hn'⟩ := ih fun z hz ↦ hLX z (List.mem_cons_of_mem _ hz)
        refine ⟨n' + 1, ?_⟩
        simpa only [List.flatten_cons, List.append_nil] using
          SensingWKAutomaton.Trace.cons hu hn'
    have htrY : ∃ nY, A.Trace nY A.start [] LY.flatten A.start := by
      induction LY using List.reverseRecOn with
      | nil => exact ⟨0, SensingWKAutomaton.Trace.nil A.start⟩
      | append_singleton ys v ih =>
        have hv : A.start ∈ A.step A.start [] v :=
          hLY v (by simp only [List.mem_append, List.mem_singleton, or_true])
        obtain ⟨n', hn'⟩ := ih fun z hz ↦ hLY z (List.mem_append_left _ hz)
        refine ⟨n' + 1, ?_⟩
        have hflat : (ys ++ [v]).flatten = ys.flatten ++ v := by
          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
        rw [hflat]
        simpa only [List.nil_append] using SensingWKAutomaton.Trace.cons hv hn'
    obtain ⟨nX, hX'⟩ := htrX
    obtain ⟨nY, hY'⟩ := htrY
    have hcomb := hX'.trans hY'
    simp only [List.append_nil] at hcomb
    exact ⟨A.start, hN'.2 ▸ Set.mem_univ A.start, nX + nY, LX.flatten, LY.flatten, hcomb, rfl⟩

/-- **Section 4.2, Proposition 7 (inclusion, `main.tex:476-485`)**:
Every language accepted by a `qDNS` sensing $5' \to 3'$ WK automaton is regular. -/
theorem qDNSLang_subset_regLang (T : Type u) : qDNSLang T ⊆ regLang T := by
  intro L hL
  rw [mem_qDNSLang_iff] at hL
  rw [mem_regLang_iff]
  rcases hL with ⟨Q, _, A, hqdns, rfl⟩
  obtain ⟨_, hN, hS⟩ := A.isQDNS_iff.mp hqdns
  obtain ⟨V, U, hVfin, hUfin, hEq⟩ := qDNS_language_eq_kstar_mul_kstar A hN hS
  rw [hEq]
  exact Cslib.Language.IsRegular.mul
    (Cslib.Language.IsRegular.kstar (isRegular_of_finite hVfin))
    (Cslib.Language.IsRegular.kstar (isRegular_of_finite hUfin))

/-! ### Example 4 (`ex-ab`, `main.tex:488-491`): `{a^n b^n | n ≥ 0}` -/

/-- The language $\{a^n b^n \mid n \ge 0\}$ for Example 4 (`ex-ab`). -/
def langAnBn {T : Type u} (a b : T) : Language T :=
  {w : List T | ∃ n : ℕ, w = List.replicate n a ++ List.replicate n b}

/-- Membership characterization for `langAnBn`. -/
theorem mem_langAnBn_iff {T : Type u} (a b : T) (w : List T) :
    w ∈ langAnBn a b ↔ ∃ n : ℕ, w = List.replicate n a ++ List.replicate n b := by
  rfl

/-- Helper: counting occurrences of `a` and `b` in `List.replicate m a ++ List.replicate n b`. -/
theorem replicate_append_replicate_inj {T : Type u} {a b : T} (hab : a ≠ b)
    {m₁ n₁ m₂ n₂ : ℕ}
    (h : List.replicate m₁ a ++ List.replicate n₁ b =
         List.replicate m₂ a ++ List.replicate n₂ b) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  classical
  have hca := congrArg (List.count a) h
  have hcb := congrArg (List.count b) h
  simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
    beq_iff_eq, hab, hab.symm, Nat.add_zero, Nat.zero_add] at hca hcb
  exact ⟨hca, hcb⟩

/-- **Section 4.2, Example 4 (part 1, `ex-ab`, `main.tex:488-491`)**:
`{a^n b^n | n ≥ 0}` is accepted by a 1-state, 1-transition `qDN` sensing $5' \to 3'$ WK
automaton. -/
theorem langAnBn_mem_qDNLang {T : Type u} (a b : T) :
    langAnBn a b ∈ qDNLang T := by
  classical
  let A : SensingWKAutomaton T Unit :=
    { start := ()
      accept := Set.univ
      step := fun _ u v ↦ if u = [a] ∧ v = [b] then Set.univ else ∅
      finite_support := by
        refine (Set.finite_singleton ((), [a], [b])).subset ?_
        rintro ⟨q, u, v⟩ hne
        cases q
        change (if u = [a] ∧ v = [b] then Set.univ else ∅).Nonempty at hne
        split_ifs at hne with h
        · rcases h with ⟨rfl, rfl⟩; rfl
        · exact False.elim (Set.not_nonempty_empty hne) }
  have hN : A.IsStateless := A.isStateless_iff.mpr ⟨fun q ↦ by cases q; rfl, rfl⟩
  rw [mem_qDNLang_iff]
  refine ⟨Unit, inferInstance, A,
    A.isQDN_iff.mpr ⟨A.isQuasiDeterministic_of_isStateless hN, hN⟩, ?_⟩
  ext w
  rw [A.mem_language_iff_exists_trace]
  constructor
  · rintro ⟨_, _, n, X, Y, htr, rfl⟩
    have hxy : ∀ {m : ℕ} {q₁ q₂ : Unit} {X' Y' : List T}, A.Trace m q₁ X' Y' q₂ →
        X' = List.replicate m a ∧ Y' = List.replicate m b := by
      intro m q₁ q₂ X' Y' h
      induction h with
      | nil _ => exact ⟨rfl, rfl⟩
      | @cons k _ _ _ x y Xr Yr hstep _ ih =>
        have hxy' : x = [a] ∧ y = [b] := by
          dsimp only [A] at hstep
          split_ifs at hstep with h1
          · exact h1
          · exact False.elim hstep
        rcases hxy' with ⟨rfl, rfl⟩
        rcases ih with ⟨rfl, rfl⟩
        refine ⟨by rw [List.replicate_succ, List.singleton_append], ?_⟩
        rw [List.replicate_succ']
    obtain ⟨rfl, rfl⟩ := hxy htr
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    refine ⟨(), Set.mem_univ (), n, List.replicate n a, List.replicate n b, ?_, rfl⟩
    induction n with
    | zero => exact SensingWKAutomaton.Trace.nil ()
    | succ k ih =>
      have hstep : () ∈ A.step () [a] [b] := by
        dsimp only [A]
        split_ifs with h
        · exact Set.mem_univ ()
        · exact False.elim (h ⟨rfl, rfl⟩)
      have htr := SensingWKAutomaton.Trace.cons hstep ih
      rw [List.singleton_append, ← List.replicate_succ, ← List.replicate_succ'] at htr
      exact htr

/-- **Section 4.2, Example 4 (part 2, `ex-ab`, `main.tex:490`)**:
For `a ≠ b`, `{a^n b^n | n ≥ 0}` is not regular, even modulo the empty word. -/
theorem langAnBn_not_isRegular_modEmpty {T : Type u} {a b : T} (hab : a ≠ b) :
    langAnBn a b ∉ modEmptyClass (regLang T) := by
  rw [mem_modEmptyClass_iff]
  rintro ⟨L, hLreg, heq⟩
  rw [mem_regLang_iff] at hLreg
  rcases hLreg with ⟨σ, hfin, M, rfl⟩
  let p := Fintype.card σ + 1
  let w := List.replicate p a ++ List.replicate p b
  have hwNe : w ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [w, List.length_append, List.length_replicate, List.length_nil] at hlen
    omega
  have hwM : w ∈ M.accepts := (langEquivModEmpty_iff.mp heq w hwNe).mp ⟨p, rfl⟩
  have hlen : Fintype.card σ ≤ w.length := by
    simp only [w, List.length_append, List.length_replicate, p]
    omega
  obtain ⟨x, y, z, hxyz, hxylen, hyNe, hpump⟩ := M.pumping_lemma hwM hlen
  have hxz_mem : x ++ z ∈ ({x} * {y}∗ * {z} : Language T) := by
    rw [Language.mem_mul]
    refine ⟨x, ?_, z, rfl, rfl⟩
    rw [Language.mem_mul]
    exact ⟨x, rfl, [], Language.nil_mem_kstar _, List.append_nil x⟩
  have hxzM : x ++ z ∈ M.accepts := hpump hxz_mem
  have hxy_pref : x ++ y <+: List.replicate p a := by
    have h1 : (x ++ y).length ≤ p := by
      rw [List.length_append]
      omega
    have htake := congrArg (List.take (x ++ y).length) hxyz
    rw [List.take_left,
      List.take_append_of_le_length (by simpa only [List.length_replicate] using h1)] at htake
    rw [← htake]
    exact List.take_prefix _ _
  have hxy_all_a : ∀ c ∈ x ++ y, c = a := by
    intro c hc
    exact List.eq_of_mem_replicate (hxy_pref.subset hc)
  have hx_eq : x = List.replicate x.length a :=
    List.eq_replicate_iff.mpr ⟨rfl, fun c hc ↦ hxy_all_a c (List.mem_append_left _ hc)⟩
  have hy_eq : y = List.replicate y.length a :=
    List.eq_replicate_iff.mpr ⟨rfl, fun c hc ↦ hxy_all_a c (List.mem_append_right _ hc)⟩
  have hz_eq : z = List.replicate (p - (x.length + y.length)) a ++ List.replicate p b := by
    have h1 : (x ++ y) ++ z =
        List.replicate (x.length + y.length) a ++
          (List.replicate (p - (x.length + y.length)) a ++ List.replicate p b) := by
      rw [← hxyz, ← List.append_assoc, ← List.replicate_add]
      have hle : x.length + y.length ≤ p := by omega
      rw [Nat.add_sub_of_le hle]
    have hxy_rep : x ++ y = List.replicate (x.length + y.length) a :=
      calc x ++ y = List.replicate x.length a ++ List.replicate y.length a :=
            congrArg₂ (· ++ ·) hx_eq hy_eq
        _ = List.replicate (x.length + y.length) a := (List.replicate_add _ _ _).symm
    rw [hxy_rep] at h1
    exact List.append_cancel_left h1
  have hxz_eq : x ++ z = List.replicate (p - y.length) a ++ List.replicate p b := by
    rw [hx_eq, hz_eq, ← List.append_assoc, ← List.replicate_add]
    have hle : x.length + y.length ≤ p := by omega
    have harith : x.length + (p - (x.length + y.length)) = p - y.length := by omega
    rw [harith]
  have hxzNe : x ++ z ≠ [] := by
    intro h
    have hl := congrArg List.length h
    rw [hxz_eq] at hl
    simp only [List.length_append, List.length_replicate, List.length_nil] at hl
    omega
  obtain ⟨m, hm⟩ := (langEquivModEmpty_iff.mp heq (x ++ z) hxzNe).mpr hxzM
  rw [hxz_eq] at hm
  obtain ⟨hm1, hm2⟩ := replicate_append_replicate_inj hab hm
  have hypos : 0 < y.length := List.length_pos_iff.mpr hyNe
  omega

/-- For `a ≠ b`, `{a^n b^n | n ≥ 0}` is not regular. -/
theorem langAnBn_not_mem_regLang {T : Type u} {a b : T} (hab : a ≠ b) :
    langAnBn a b ∉ regLang T :=
  fun h ↦ langAnBn_not_isRegular_modEmpty hab
    (mem_modEmptyClass_iff.mpr ⟨langAnBn a b, h, langEquivModEmpty_iff.mpr fun _ _ ↦ Iff.rfl⟩)

/-! ### Proposition 8 (`1>REG`, `main.tex:500-513`): `REG ⊆ qD1` and Palindromes -/

/-- **Section 4.2, Proposition 8 (inclusion, `main.tex:504-505`)**:
Over a finite alphabet `T`, every regular language is accepted by a `qD1` (in fact `D1`)
sensing $5' \to 3'$ WK automaton (reading only with the left head). -/
theorem regLang_subset_qD1Lang (T : Type u) [Finite T] :
    regLang T ⊆ qD1Lang T := by
  intro L hL
  rw [mem_regLang_iff] at hL
  rcases hL with ⟨Q, hfin, M, rfl⟩
  let A : SensingWKAutomaton T Q :=
    { start := M.start
      accept := M.accept
      step := fun q u v ↦ match u, v with
        | [a], [] => {M.step q a}
        | _, _ => ∅
      finite_support := by
        have hfinPair : (Set.univ : Set (Q × T)).Finite := Set.finite_univ
        refine (hfinPair.image fun qt : Q × T ↦ (qt.1, [qt.2], ([] : List T))).subset ?_
        rintro ⟨q, u, v⟩ hne
        cases u with
        | nil => exact False.elim (Set.not_nonempty_empty hne)
        | cons a u' =>
          cases u' with
          | cons _ _ => exact False.elim (Set.not_nonempty_empty hne)
          | nil =>
            cases v with
            | cons _ _ => exact False.elim (Set.not_nonempty_empty hne)
            | nil => exact ⟨(q, a), Set.mem_univ _, rfl⟩ }
  have h1 : A.IsOneLimited := by
    rw [A.isOneLimited_iff]
    intro q p u v hp
    cases u with
    | nil => exact False.elim hp
    | cons a u' =>
      cases u' with
      | cons _ _ => exact False.elim hp
      | nil =>
        cases v with
        | cons _ _ => exact False.elim hp
        | nil => exact Or.inl ⟨rfl, rfl⟩
  have hdet : A.IsDeterministic := by
    rw [A.isDeterministic_iff]
    intro q p₁ p₂ w w₁ w₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hw₁ hw₂
    cases x₁ with
    | nil => exact False.elim hp₁
    | cons a₁ x₁' =>
      cases x₁' with
      | cons _ _ => exact False.elim hp₁
      | nil =>
        cases y₁ with
        | cons _ _ => exact False.elim hp₁
        | nil =>
          cases x₂ with
          | nil => exact False.elim hp₂
          | cons a₂ x₂' =>
            cases x₂' with
            | cons _ _ => exact False.elim hp₂
            | nil =>
              cases y₂ with
              | cons _ _ => exact False.elim hp₂
              | nil =>
                have ha : a₁ = a₂ := by
                  have h := hw₁.symm.trans hw₂
                  simp only [List.cons_append, List.nil_append, List.append_nil,
                    List.cons.injEq] at h
                  exact h.1
                subst ha
                have h1' : p₁ = M.step q a₁ := hp₁
                have h2' : p₂ = M.step q a₁ := hp₂
                exact ⟨rfl, rfl, h1'.trans h2'.symm⟩
  have hlang : A.language = M.accepts := by
    have heval : ∀ (w : List T) (q q' : Q), A.Reaches (q, w) (q', []) ↔ M.evalFrom q w = q' := by
      intro w
      induction w with
      | nil =>
        intro q q'
        simp only [DFA.evalFrom_nil]
        constructor
        · intro hreach
          rcases Relation.ReflTransGen.cases_head hreach with hEq | ⟨_, hstep, _⟩
          · exact (Prod.mk.inj hEq).1
          · rcases (A.step_iff _ _).mp hstep with ⟨x, y, hst, hw0⟩
            have h1x := (A.isOneLimited_iff.mp h1) _ _ x y hst
            have hlen := congrArg List.length hw0
            simp only [List.length_nil, List.length_append] at hlen
            rcases h1x with ⟨hx, _⟩ | ⟨_, hy⟩ <;> omega
        · rintro rfl; exact Relation.ReflTransGen.refl
      | cons a u ih =>
        intro q q'
        simp only [DFA.evalFrom_cons]
        constructor
        · intro hreach
          rcases Relation.ReflTransGen.cases_head hreach with hEq | ⟨c, hstep, hrest⟩
          · cases (Prod.mk.inj hEq).2
          · rcases (A.step_iff _ _).mp hstep with ⟨x, y, hst, hw⟩
            cases x with
            | nil => exact False.elim hst
            | cons a' x' =>
              cases x' with
              | cons _ _ => exact False.elim hst
              | nil =>
                cases y with
                | cons _ _ => exact False.elim hst
                | nil =>
                  simp only [List.cons_append, List.nil_append, List.append_nil,
                    List.cons.injEq] at hw
                  rcases hw with ⟨rfl, hu⟩
                  have hc1 : c.1 = M.step q a := hst
                  rcases c with ⟨r, wr⟩
                  simp only at hc1 hu
                  subst hc1 hu
                  exact (ih (M.step q a) q').mp hrest
        · intro hev
          have hrest := (ih (M.step q a) q').mpr hev
          exact Relation.ReflTransGen.head
            (SensingWKAutomaton.Step.mk (x := [a]) (y := []) rfl
              (by simp only [List.cons_append, List.nil_append, List.append_nil])) hrest
    ext w
    rw [A.mem_language_iff, DFA.mem_accepts, DFA.eval]
    constructor
    · rintro ⟨qF, hqF, hreach⟩
      rw [(heval w M.start qF).mp hreach]
      exact hqF
    · intro hacc
      exact ⟨M.evalFrom M.start w, hacc, (heval w M.start _).mpr rfl⟩
  rw [mem_qD1Lang_iff]
  exact ⟨Q, hfin, A, A.isQD1_iff.mpr ⟨A.isQuasiDeterministic_of_isDeterministic hdet, h1⟩, hlang⟩

/-- Palindromes over `{a, b}` (Proposition 8, `main.tex:507-513`). -/
def langPalindromes {T : Type u} (a b : T) : Language T :=
  {w : List T | w.reverse = w ∧ ∀ c ∈ w, c = a ∨ c = b}

/-- Membership characterization for `langPalindromes`. -/
theorem mem_langPalindromes_iff {T : Type u} (a b : T) (w : List T) :
    w ∈ langPalindromes a b ↔ w.reverse = w ∧ ∀ c ∈ w, c = a ∨ c = b := by
  rfl

/-- Three states for the palindrome `qDF1` automaton (`main.tex:507-510`). -/
private inductive PalState : Type
  | q
  | p
  | r
  deriving DecidableEq

private instance : Fintype PalState where
  elems := {.q, .p, .r}
  complete x := by cases x <;> decide

/-- **Section 4.2, Proposition 8 (witness, `main.tex:507-512`)**:
For `a ≠ b`, `langPalindromes a b` is accepted by the 3-state `qDF1` sensing $5' \to 3'$ WK
automaton `({q, p, r}, q, {q, p, r}, δ)` with `{p} = δ(q, a, λ)`, `{q} = δ(p, λ, a)`,
`{r} = δ(q, b, λ)`, `{q} = δ(r, λ, b)`. -/
theorem langPalindromes_mem_qDF1Lang {T : Type u} {a b : T} (hab : a ≠ b) :
    langPalindromes a b ∈ qDF1Lang T := by
  classical
  let A : SensingWKAutomaton T PalState :=
    { start := .q
      accept := Set.univ
      step := fun s u v ↦ match s with
        | .q =>
          if u = [a] ∧ v = [] then {.p}
          else if u = [b] ∧ v = [] then {.r}
          else ∅
        | .p => if u = [] ∧ v = [a] then {.q} else ∅
        | .r => if u = [] ∧ v = [b] then {.q} else ∅
      finite_support := by
        let S : Set (PalState × List T × List T) :=
          {(.q, [a], []), (.q, [b], []), (.p, [], [a]), (.r, [], [b])}
        have hfin : S.Finite :=
          Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))
        refine hfin.subset ?_
        rintro ⟨s, u, v⟩ hne
        cases s with
        | q =>
          change Set.Nonempty (if u = [a] ∧ v = [] then {PalState.p}
            else if u = [b] ∧ v = [] then {PalState.r} else ∅) at hne
          split_ifs at hne with h1 h2
          · rcases h1 with ⟨rfl, rfl⟩; exact Or.inl rfl
          · rcases h2 with ⟨rfl, rfl⟩; exact Or.inr (Or.inl rfl)
          · exact False.elim (Set.not_nonempty_empty hne)
        | p =>
          change Set.Nonempty (if u = [] ∧ v = [a] then {PalState.q} else ∅) at hne
          split_ifs at hne with h1
          · rcases h1 with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inl rfl))
          · exact False.elim (Set.not_nonempty_empty hne)
        | r =>
          change Set.Nonempty (if u = [] ∧ v = [b] then {PalState.q} else ∅) at hne
          split_ifs at hne with h1
          · rcases h1 with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr rfl))
          · exact False.elim (Set.not_nonempty_empty hne) }
  have h1 : A.IsOneLimited := by
    rw [A.isOneLimited_iff]
    intro s s' u v hp
    cases s with
    | q =>
      dsimp only [A] at hp
      split_ifs at hp with h1 h2
      · rcases h1 with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
      · rcases h2 with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
      · exact False.elim hp
    | p =>
      dsimp only [A] at hp
      split_ifs at hp with h1
      · rcases h1 with ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim hp
    | r =>
      dsimp only [A] at hp
      split_ifs at hp with h1
      · rcases h1 with ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim hp
  have hdet : A.IsDeterministic := by
    rw [A.isDeterministic_iff]
    intro s s₁ s₂ w w₁ w₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hw₁ hw₂
    cases s with
    | q =>
      dsimp only [A] at hp₁ hp₂
      split_ifs at hp₁ with h1a h1b <;> split_ifs at hp₂ with h2a h2b
      · rcases h1a with ⟨rfl, rfl⟩; rcases h2a with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, (Set.mem_singleton_iff.mp hp₁).trans (Set.mem_singleton_iff.mp hp₂).symm⟩
      · rcases h1a with ⟨rfl, rfl⟩; rcases h2b with ⟨rfl, rfl⟩
        have h := hw₁.symm.trans hw₂
        simp only [List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at h
        exact False.elim (hab h.1)
      · exact False.elim hp₂
      · rcases h1b with ⟨rfl, rfl⟩; rcases h2a with ⟨rfl, rfl⟩
        have h := hw₁.symm.trans hw₂
        simp only [List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at h
        exact False.elim (hab h.1.symm)
      · rcases h1b with ⟨rfl, rfl⟩; rcases h2b with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, (Set.mem_singleton_iff.mp hp₁).trans (Set.mem_singleton_iff.mp hp₂).symm⟩
      · exact False.elim hp₂
      · exact False.elim hp₁
      · exact False.elim hp₁
      · exact False.elim hp₁
    | p =>
      dsimp only [A] at hp₁ hp₂
      split_ifs at hp₁ with h1 <;> split_ifs at hp₂ with h2
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, (Set.mem_singleton_iff.mp hp₁).trans (Set.mem_singleton_iff.mp hp₂).symm⟩
      · exact False.elim hp₂
      · exact False.elim hp₁
      · exact False.elim hp₁
    | r =>
      dsimp only [A] at hp₁ hp₂
      split_ifs at hp₁ with h1 <;> split_ifs at hp₂ with h2
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, (Set.mem_singleton_iff.mp hp₁).trans (Set.mem_singleton_iff.mp hp₂).symm⟩
      · exact False.elim hp₂
      · exact False.elim hp₁
      · exact False.elim hp₁
  have hlang : A.language = langPalindromes a b := by
    have hacc_iff : ∀ (n : ℕ) (w : List T), w.length ≤ n →
        ((∃ sF, A.Reaches (.q, w) (sF, [])) ↔ (w.reverse = w ∧ ∀ c ∈ w, c = a ∨ c = b)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro w hlen
        cases w with
        | nil =>
          exact ⟨fun _ ↦ ⟨rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩,
            fun _ ↦ ⟨.q, Relation.ReflTransGen.refl⟩⟩
        | cons c rest =>
          constructor
          · rintro ⟨sF, hreach⟩
            rcases Relation.ReflTransGen.cases_head hreach with hEq | ⟨s₁, hstep, hrest⟩
            · cases (Prod.mk.inj hEq).2
            · rcases (A.step_iff _ _).mp hstep with ⟨x, y, hst, hw⟩
              dsimp only [A] at hst
              split_ifs at hst with hqa hqb
              · rcases hqa with ⟨rfl, rfl⟩
                have hs₁ : s₁.1 = .p := hst
                simp only [List.cons_append, List.nil_append, List.append_nil,
                  List.cons.injEq] at hw
                rcases hw with ⟨rfl, hrw⟩
                rcases s₁ with ⟨st, wr⟩
                simp only at hs₁ hrw
                subst hs₁ hrw
                rcases Relation.ReflTransGen.cases_head hrest with hEq2 | ⟨s₂, hstep2, hrest2⟩
                · have hnil : rest = [] := (Prod.mk.inj hEq2).2
                  subst hnil
                  exact ⟨rfl, fun z hz ↦ Or.inl (List.mem_singleton.mp hz)⟩
                · rcases (A.step_iff _ _).mp hstep2 with ⟨x2, y2, hst2, hw2⟩
                  dsimp only [A] at hst2
                  split_ifs at hst2 with hpa
                  · rcases hpa with ⟨rfl, rfl⟩
                    have hs₂ : s₂.1 = .q := hst2
                    rcases s₂ with ⟨st2, wr2⟩
                    simp only [List.nil_append] at hs₂ hw2
                    subst hs₂ hw2
                    have hwr2len : wr2.length < n := by
                      simp only [List.length_cons, List.length_append] at hlen
                      omega
                    obtain ⟨hrev, hall⟩ := (ih wr2.length hwr2len wr2 le_rfl).mp ⟨sF, hrest2⟩
                    refine ⟨by simp only [List.reverse_cons, List.reverse_append, List.reverse_nil,
                      List.nil_append, List.cons_append, hrev], ?_⟩
                    intro z hz
                    rcases List.mem_cons.mp hz with rfl | hz'
                    · exact Or.inl rfl
                    · rcases List.mem_append.mp hz' with h1 | h2
                      · exact hall z h1
                      · exact Or.inl (List.mem_singleton.mp h2)
                  · exact False.elim hst2
              · rcases hqb with ⟨rfl, rfl⟩
                have hs₁ : s₁.1 = .r := hst
                simp only [List.cons_append, List.nil_append, List.append_nil,
                  List.cons.injEq] at hw
                rcases hw with ⟨rfl, hrw⟩
                rcases s₁ with ⟨st, wr⟩
                simp only at hs₁ hrw
                subst hs₁ hrw
                rcases Relation.ReflTransGen.cases_head hrest with hEq2 | ⟨s₂, hstep2, hrest2⟩
                · have hnil : rest = [] := (Prod.mk.inj hEq2).2
                  subst hnil
                  exact ⟨rfl, fun z hz ↦ Or.inr (List.mem_singleton.mp hz)⟩
                · rcases (A.step_iff _ _).mp hstep2 with ⟨x2, y2, hst2, hw2⟩
                  dsimp only [A] at hst2
                  split_ifs at hst2 with hrb
                  · rcases hrb with ⟨rfl, rfl⟩
                    have hs₂ : s₂.1 = .q := hst2
                    rcases s₂ with ⟨st2, wr2⟩
                    simp only [List.nil_append] at hs₂ hw2
                    subst hs₂ hw2
                    have hwr2len : wr2.length < n := by
                      simp only [List.length_cons, List.length_append] at hlen
                      omega
                    obtain ⟨hrev, hall⟩ := (ih wr2.length hwr2len wr2 le_rfl).mp ⟨sF, hrest2⟩
                    refine ⟨by simp only [List.reverse_cons, List.reverse_append, List.reverse_nil,
                      List.nil_append, List.cons_append, hrev], ?_⟩
                    intro z hz
                    rcases List.mem_cons.mp hz with rfl | hz'
                    · exact Or.inr rfl
                    · rcases List.mem_append.mp hz' with h1 | h2
                      · exact hall z h1
                      · exact Or.inr (List.mem_singleton.mp h2)
                  · exact False.elim hst2
              · exact False.elim hst
          · rintro ⟨hrev, hall⟩
            have hc := hall c List.mem_cons_self
            cases rest with
            | nil =>
              rcases hc with rfl | rfl
              · refine ⟨.p, Relation.ReflTransGen.single (SensingWKAutomaton.Step.mk
                  (x := [c]) (y := []) ?_ rfl)⟩
                simp only [A, and_self, ↓reduceIte, Set.mem_singleton_iff]
              · refine ⟨.r, Relation.ReflTransGen.single (SensingWKAutomaton.Step.mk
                  (x := [c]) (y := []) ?_ rfl)⟩
                dsimp only [A]
                split_ifs with h1 h2
                · exact False.elim (hab (List.cons.inj h1.1).1.symm)
                · exact Set.mem_singleton _
                · exact False.elim (h2 ⟨rfl, rfl⟩)
            | cons d rest' =>
              have hne : (d :: rest') ≠ [] := List.cons_ne_nil d rest'
              cases hrevr : (d :: rest').reverse with
              | nil =>
                have h0 := congrArg List.reverse hrevr
                simp only [List.reverse_reverse, List.reverse_nil] at h0
                exact False.elim (hne h0)
              | cons last midRev =>
                have hsplit : d :: rest' = midRev.reverse ++ [last] := by
                  have h0 := congrArg List.reverse hrevr
                  rw [List.reverse_reverse, List.reverse_cons] at h0
                  exact h0
                have hrev2 : last :: (midRev ++ [c]) = c :: (midRev.reverse ++ [last]) := by
                  have h0 := hrev
                  rw [List.reverse_cons, hrevr] at h0
                  simpa only [List.cons_append, hsplit] using h0
                have hlast : last = c := (List.cons.inj hrev2).1
                subst last
                have hmidRev : midRev.reverse = midRev := by
                  have htail := (List.cons.inj hrev2).2
                  have h1 := List.append_cancel_right htail
                  exact h1.symm
                have hmid_rev : midRev.reverse.reverse = midRev.reverse := by
                  rw [List.reverse_reverse, hmidRev]
                have hmid_all : ∀ z ∈ midRev.reverse, z = a ∨ z = b := by
                  intro z hz
                  apply hall z
                  refine List.mem_cons_of_mem c ?_
                  rw [hsplit]
                  exact List.mem_append_left _ hz
                have hmid_len : midRev.reverse.length < n := by
                  have hl := congrArg List.length hsplit
                  simp only [List.length_cons, List.length_append] at hlen hl
                  omega
                obtain ⟨sF, hreachMid⟩ :=
                  (ih midRev.reverse.length hmid_len midRev.reverse le_rfl).mpr ⟨hmid_rev, hmid_all⟩
                rw [hsplit]
                rcases hc with rfl | rfl
                · have hst1 : PalState.p ∈ A.step .q [c] [] := by
                    simp only [A, and_self, ↓reduceIte, Set.mem_singleton_iff]
                  have hst2 : PalState.q ∈ A.step .p [] [c] := by
                    simp only [A, and_self, ↓reduceIte, Set.mem_singleton_iff]
                  refine ⟨sF, Relation.ReflTransGen.head
                    (SensingWKAutomaton.Step.mk (w' := midRev.reverse ++ [c]) hst1
                      (by simp only [List.cons_append, List.nil_append, List.append_nil])) ?_⟩
                  exact Relation.ReflTransGen.head
                    (SensingWKAutomaton.Step.mk (w' := midRev.reverse) hst2
                      (by simp only [List.nil_append])) hreachMid
                · have hst1 : PalState.r ∈ A.step .q [c] [] := by
                    dsimp only [A]
                    split_ifs with h1 h2
                    · exact False.elim (hab (List.cons.inj h1.1).1.symm)
                    · exact Set.mem_singleton _
                    · exact False.elim (h2 ⟨rfl, rfl⟩)
                  have hst2 : PalState.q ∈ A.step .r [] [c] := by
                    simp only [A, and_self, ↓reduceIte, Set.mem_singleton_iff]
                  refine ⟨sF, Relation.ReflTransGen.head
                    (SensingWKAutomaton.Step.mk (w' := midRev.reverse ++ [c]) hst1
                      (by simp only [List.cons_append, List.nil_append, List.append_nil])) ?_⟩
                  exact Relation.ReflTransGen.head
                    (SensingWKAutomaton.Step.mk (w' := midRev.reverse) hst2
                      (by simp only [List.nil_append])) hreachMid
    ext w
    rw [A.mem_language_iff]
    simp only [A, Set.mem_univ, true_and]
    exact hacc_iff w.length w le_rfl
  rw [mem_qDF1Lang_iff]
  exact ⟨PalState, inferInstance, A,
    A.isQDF1_iff.mpr ⟨A.isQuasiDeterministic_of_isDeterministic hdet,
      A.isAllFinal_iff.mpr rfl, h1⟩, hlang⟩

/-- **Section 4.2, Proposition 8 (non-regularity, `main.tex:512-513`)**:
For `a ≠ b`, `langPalindromes a b` is not regular, even modulo the empty word. -/
theorem langPalindromes_not_isRegular_modEmpty {T : Type u} {a b : T} (hab : a ≠ b) :
    langPalindromes a b ∉ modEmptyClass (regLang T) := by
  rw [mem_modEmptyClass_iff]
  rintro ⟨L, hLreg, heq⟩
  rw [mem_regLang_iff] at hLreg
  rcases hLreg with ⟨σ, hfin, M, rfl⟩
  let p := Fintype.card σ + 1
  let w := List.replicate p a ++ [b] ++ List.replicate p a
  have hwPal : w ∈ langPalindromes a b := by
    refine ⟨?_, ?_⟩
    · simp only [w, List.reverse_append, List.reverse_replicate, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.append_assoc]
    · intro c hc
      simp only [w, List.mem_append, List.mem_replicate, List.mem_singleton] at hc
      rcases hc with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hwNe : w ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [w, List.length_append, List.length_replicate, List.length_singleton,
      List.length_nil] at hl
    omega
  have hwM : w ∈ M.accepts := (langEquivModEmpty_iff.mp heq w hwNe).mp hwPal
  have hlen : Fintype.card σ ≤ w.length := by
    simp only [w, List.length_append, List.length_replicate, List.length_singleton, p]
    omega
  obtain ⟨x, y, z, hxyz, hxylen, hyNe, hpump⟩ := M.pumping_lemma hwM hlen
  have hxz_mem : x ++ z ∈ ({x} * {y}∗ * {z} : Language T) := by
    rw [Language.mem_mul]
    refine ⟨x, ?_, z, rfl, rfl⟩
    rw [Language.mem_mul]
    exact ⟨x, rfl, [], Language.nil_mem_kstar _, List.append_nil x⟩
  have hxzM : x ++ z ∈ M.accepts := hpump hxz_mem
  have hxy_pref : x ++ y <+: List.replicate p a := by
    have h1 : (x ++ y).length ≤ p := by
      rw [List.length_append]; omega
    have htake := congrArg (List.take (x ++ y).length) hxyz
    dsimp only [w] at htake
    rw [List.take_left, List.append_assoc,
      List.take_append_of_le_length (by simpa only [List.length_replicate] using h1)] at htake
    rw [← htake]
    exact List.take_prefix _ _
  have hxy_all_a : ∀ c ∈ x ++ y, c = a :=
    fun c hc ↦ List.eq_of_mem_replicate (hxy_pref.subset hc)
  have hx_eq : x = List.replicate x.length a :=
    List.eq_replicate_iff.mpr ⟨rfl, fun c hc ↦ hxy_all_a c (List.mem_append_left _ hc)⟩
  have hy_eq : y = List.replicate y.length a :=
    List.eq_replicate_iff.mpr ⟨rfl, fun c hc ↦ hxy_all_a c (List.mem_append_right _ hc)⟩
  have hz_eq : z = List.replicate (p - (x.length + y.length)) a ++ [b] ++ List.replicate p a := by
    have h1 : (x ++ y) ++ z =
        List.replicate (x.length + y.length) a ++
          (List.replicate (p - (x.length + y.length)) a ++ [b] ++ List.replicate p a) := by
      rw [← hxyz]
      simp only [w, List.append_assoc]
      rw [← List.append_assoc (List.replicate (x.length + y.length) a), ← List.replicate_add]
      have hle : x.length + y.length ≤ p := by omega
      rw [Nat.add_sub_of_le hle]
    have hxy_rep : x ++ y = List.replicate (x.length + y.length) a :=
      calc x ++ y = List.replicate x.length a ++ List.replicate y.length a :=
            congrArg₂ (· ++ ·) hx_eq hy_eq
        _ = List.replicate (x.length + y.length) a := (List.replicate_add _ _ _).symm
    rw [hxy_rep] at h1
    exact List.append_cancel_left h1
  have hxz_eq : x ++ z = List.replicate (p - y.length) a ++ [b] ++ List.replicate p a := by
    rw [hx_eq, hz_eq]
    simp only [List.append_assoc]
    rw [← List.append_assoc (List.replicate x.length a), ← List.replicate_add]
    have hle : x.length + y.length ≤ p := by omega
    have harith : x.length + (p - (x.length + y.length)) = p - y.length := by omega
    rw [harith]
  have hxzNe : x ++ z ≠ [] := by
    intro h
    have hl := congrArg List.length h
    rw [hxz_eq] at hl
    simp only [List.length_append, List.length_replicate, List.length_singleton,
      List.length_nil] at hl
    omega
  have hxzPal := (langEquivModEmpty_iff.mp heq (x ++ z) hxzNe).mpr hxzM
  have hrev := hxzPal.1
  rw [hxz_eq] at hrev
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.append_assoc] at hrev
  have hypos : 0 < y.length := List.length_pos_iff.mpr hyNe
  have hlt : p - y.length < p := by omega
  have hget := congrArg (fun l ↦ l[p - y.length]?) hrev
  have hl1 :
      (List.replicate p a ++ ([b] ++ List.replicate (p - y.length) a))[p - y.length]? = some a := by
    rw [List.getElem?_append_left (by simp only [List.length_replicate]; omega)]
    rw [List.getElem?_replicate]
    split_ifs
    rfl
  have hl2 :
      (List.replicate (p - y.length) a ++ ([b] ++ List.replicate p a))[p - y.length]? = some b := by
    rw [List.getElem?_append_right (by simp only [List.length_replicate, le_refl])]
    simp only [List.length_replicate, Nat.sub_self, List.singleton_append, List.getElem?_cons_zero]
  rw [hl1, hl2] at hget
  exact hab (Option.some.inj hget)

/-- For `a ≠ b`, `langPalindromes a b` is not regular. -/
theorem langPalindromes_not_mem_regLang {T : Type u} {a b : T} (hab : a ≠ b) :
    langPalindromes a b ∉ regLang T :=
  fun h ↦ langPalindromes_not_isRegular_modEmpty hab
    (mem_modEmptyClass_iff.mpr ⟨langPalindromes a b, h,
      langEquivModEmpty_iff.mpr fun _ _ ↦ Iff.rfl⟩)

/-! ### Lemma 2 (`lm-bab`, `main.tex:518-525`): `b^* a b^* ∉ qDF` -/

/-- The regular language $L' = b^* a b^*$ (Lemma 2, `lm-bab`, and Proposition 13). -/
def langBab {T : Type u} (a b : T) : Language T :=
  {w : List T | ∃ m n : ℕ, w = List.replicate m b ++ [a] ++ List.replicate n b}

/-- Membership characterization for `langBab`. -/
theorem mem_langBab_iff {T : Type u} (a b : T) (w : List T) :
    w ∈ langBab a b ↔ ∃ m n : ℕ, w = List.replicate m b ++ [a] ++ List.replicate n b := by
  rfl

/-- `langBab a b` is regular (`{[b]}∗ * {[a]} * {[b]}∗`). -/
theorem langBab_isRegular {T : Type u} (a b : T) : (langBab a b).IsRegular := by
  have hEq : langBab a b = ({[b]} : Language T)∗ * {[a]} * ({[b]} : Language T)∗ := by
    ext w
    simp only [langBab, Language.mem_mul, mem_kstar_singleton_char_iff]
    constructor
    · rintro ⟨m, n, rfl⟩
      exact ⟨List.replicate m b ++ [a], ⟨List.replicate m b, ⟨m, rfl⟩, [a], rfl, rfl⟩,
        List.replicate n b, ⟨n, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨m, rfl⟩, _, rfl, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
      exact ⟨m, n, rfl⟩
  rw [hEq]
  exact Cslib.Language.IsRegular.mul
    (Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char b))
      (Cslib.Language.IsRegular.char a))
    (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char b))

/-- Direct 2-state `qD1` automaton for `b^* a b^*` (Proposition 13, `main.tex:634`):
`({q, p}, q, {p}, δ)` with `{q} = δ(q, b, λ)`, `{p} = δ(q, a, λ)`, `{p} = δ(p, b, λ)`. -/
theorem langBab_mem_qD1Lang {T : Type u} {a b : T} (hab : a ≠ b) :
    langBab a b ∈ qD1Lang T := by
  classical
  let A : SensingWKAutomaton T Bool :=
    { start := false
      accept := {true}
      step := fun s u v ↦ match s with
        | false =>
          if u = [b] ∧ v = [] then {false}
          else if u = [a] ∧ v = [] then {true}
          else ∅
        | true => if u = [b] ∧ v = [] then {true} else ∅
      finite_support := by
        let S : Set (Bool × List T × List T) :=
          {(false, [b], []), (false, [a], []), (true, [b], [])}
        have hfin : S.Finite :=
          Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
        refine hfin.subset ?_
        rintro ⟨s, u, v⟩ hne
        cases s with
        | false =>
          change Set.Nonempty (if u = [b] ∧ v = [] then {false}
            else if u = [a] ∧ v = [] then {true} else ∅) at hne
          split_ifs at hne with h1 h2
          · rcases h1 with ⟨rfl, rfl⟩; exact Or.inl rfl
          · rcases h2 with ⟨rfl, rfl⟩; exact Or.inr (Or.inl rfl)
          · exact False.elim (Set.not_nonempty_empty hne)
        | true =>
          change Set.Nonempty (if u = [b] ∧ v = [] then {true} else ∅) at hne
          split_ifs at hne with h1
          · rcases h1 with ⟨rfl, rfl⟩; exact Or.inr (Or.inr rfl)
          · exact False.elim (Set.not_nonempty_empty hne) }
  have h1 : A.IsOneLimited := by
    rw [A.isOneLimited_iff]
    intro s s' u v hp
    cases s with
    | false =>
      dsimp only [A] at hp
      split_ifs at hp with h1 h2
      · rcases h1 with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
      · rcases h2 with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
      · exact False.elim hp
    | true =>
      dsimp only [A] at hp
      split_ifs at hp with h1
      · rcases h1 with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
      · exact False.elim hp
  have hdet : A.IsDeterministic := by
    rw [A.isDeterministic_iff]
    intro s s₁ s₂ w w₁ w₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hw₁ hw₂
    cases s with
    | false =>
      dsimp only [A] at hp₁ hp₂
      split_ifs at hp₁ with h1b h1a <;> split_ifs at hp₂ with h2b h2a
      · rcases h1b with ⟨rfl, rfl⟩; rcases h2b with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, (Set.mem_singleton_iff.mp hp₁).trans (Set.mem_singleton_iff.mp hp₂).symm⟩
      · rcases h1b with ⟨rfl, rfl⟩; rcases h2a with ⟨rfl, rfl⟩
        have h := hw₁.symm.trans hw₂
        simp only [List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at h
        exact False.elim (hab h.1.symm)
      · exact False.elim hp₂
      · rcases h1a with ⟨rfl, rfl⟩; rcases h2b with ⟨rfl, rfl⟩
        have h := hw₁.symm.trans hw₂
        simp only [List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at h
        exact False.elim (hab h.1)
      · rcases h1a with ⟨rfl, rfl⟩; rcases h2a with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, (Set.mem_singleton_iff.mp hp₁).trans (Set.mem_singleton_iff.mp hp₂).symm⟩
      · exact False.elim hp₂
      · exact False.elim hp₁
      · exact False.elim hp₁
      · exact False.elim hp₁
    | true =>
      dsimp only [A] at hp₁ hp₂
      split_ifs at hp₁ with h1 <;> split_ifs at hp₂ with h2
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, (Set.mem_singleton_iff.mp hp₁).trans (Set.mem_singleton_iff.mp hp₂).symm⟩
      · exact False.elim hp₂
      · exact False.elim hp₁
      · exact False.elim hp₁
  have htrue : ∀ w : List T, A.Reaches (true, w) (true, []) ↔ ∃ n : ℕ, w = List.replicate n b := by
    intro w
    induction w with
    | nil => exact ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ Relation.ReflTransGen.refl⟩
    | cons c u ih =>
      constructor
      · intro hr
        rcases Relation.ReflTransGen.cases_head hr with hEq | ⟨s₁, hstep, hrest⟩
        · cases (Prod.mk.inj hEq).2
        · rcases (A.step_iff _ _).mp hstep with ⟨x, y, hst, hw⟩
          dsimp only [A] at hst
          split_ifs at hst with h1
          · rcases h1 with ⟨rfl, rfl⟩
            have hs₁ : s₁.1 = true := hst
            simp only [List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at hw
            rcases hw with ⟨rfl, hu⟩
            rcases s₁ with ⟨st, wr⟩
            simp only at hs₁ hu
            subst hs₁ hu
            obtain ⟨n, rfl⟩ := ih.mp hrest
            exact ⟨n + 1, by rw [List.replicate_succ]⟩
          · exact False.elim hst
      · rintro ⟨n, hn⟩
        cases n with
        | zero => cases hn
        | succ k =>
          rw [List.replicate_succ] at hn
          rcases List.cons.inj hn with ⟨hc, hu⟩
          rw [hc, hu]
          have hst : true ∈ A.step true [b] [] := by
            dsimp only [A]
            split_ifs with h1
            · exact Set.mem_singleton _
            · exact False.elim (h1 ⟨rfl, rfl⟩)
          exact Relation.ReflTransGen.head
            (SensingWKAutomaton.Step.mk hst
              (by simp only [List.cons_append, List.nil_append, List.append_nil]))
            (hu ▸ ih.mpr ⟨k, hu⟩)
  have hfalse : ∀ w : List T, A.Reaches (false, w) (true, []) ↔ w ∈ langBab a b := by
    intro w
    induction w with
    | nil =>
      constructor
      · intro hr
        rcases Relation.ReflTransGen.cases_head hr with hEq | ⟨_, hstep, _⟩
        · cases (Prod.mk.inj hEq).1
        · rcases (A.step_iff _ _).mp hstep with ⟨x, y, hst, hw⟩
          have h1x := (A.isOneLimited_iff.mp h1) _ _ x y hst
          have hl := congrArg List.length hw
          simp only [List.length_nil, List.length_append] at hl
          rcases h1x with ⟨hx, _⟩ | ⟨_, hy⟩ <;> omega
      · rintro ⟨m, n, h⟩
        have hl := congrArg List.length h
        simp only [List.length_nil, List.length_append, List.length_replicate,
          List.length_singleton] at hl
        omega
    | cons c u ih =>
      constructor
      · intro hr
        rcases Relation.ReflTransGen.cases_head hr with hEq | ⟨s₁, hstep, hrest⟩
        · cases (Prod.mk.inj hEq).1
        · rcases (A.step_iff _ _).mp hstep with ⟨x, y, hst, hw⟩
          dsimp only [A] at hst
          split_ifs at hst with hb ha
          · rcases hb with ⟨rfl, rfl⟩
            have hs₁ : s₁.1 = false := hst
            simp only [List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at hw
            rcases hw with ⟨rfl, hu⟩
            rcases s₁ with ⟨st, wr⟩
            simp only at hs₁ hu
            subst hs₁ hu
            obtain ⟨m, n, rfl⟩ := ih.mp hrest
            exact ⟨m + 1, n, by simp only [List.replicate_succ, List.cons_append]⟩
          · rcases ha with ⟨rfl, rfl⟩
            have hs₁ : s₁.1 = true := hst
            simp only [List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at hw
            rcases hw with ⟨rfl, hu⟩
            rcases s₁ with ⟨st, wr⟩
            simp only at hs₁ hu
            subst hs₁ hu
            obtain ⟨n, rfl⟩ := (htrue u).mp hrest
            exact ⟨0, n, rfl⟩
          · exact False.elim hst
      · rintro ⟨m, n, h⟩
        cases m with
        | zero =>
          simp only [List.replicate_zero, List.nil_append, List.cons_append] at h
          rcases List.cons.inj h with ⟨hc, hu⟩
          rw [hc, hu]
          have hst : true ∈ A.step false [a] [] := by
            dsimp only [A]
            split_ifs with h1 h2
            · exact False.elim (hab (List.cons.inj h1.1).1)
            · exact Set.mem_singleton _
            · exact False.elim (h2 ⟨rfl, rfl⟩)
          exact Relation.ReflTransGen.head
            (SensingWKAutomaton.Step.mk hst
              (by simp only [List.cons_append, List.nil_append, List.append_nil]))
            ((htrue _).mpr ⟨n, rfl⟩)
        | succ k =>
          simp only [List.replicate_succ, List.cons_append] at h
          rcases List.cons.inj h with ⟨hc, hu⟩
          rw [hc, hu]
          have hst : false ∈ A.step false [b] [] := by
            simp only [A, and_self, ↓reduceIte, Set.mem_singleton_iff]
          exact Relation.ReflTransGen.head
            (SensingWKAutomaton.Step.mk hst
              (by simp only [List.cons_append, List.nil_append, List.append_nil]))
            (hu ▸ ih.mpr ⟨k, n, hu⟩)
  rw [mem_qD1Lang_iff]
  refine ⟨Bool, inferInstance, A,
    A.isQD1_iff.mpr ⟨A.isQuasiDeterministic_of_isDeterministic hdet, h1⟩, ?_⟩
  ext w
  rw [A.mem_language_iff]
  constructor
  · rintro ⟨qF, hqF, hr⟩
    have hq : qF = true := hqF
    subst hq
    exact (hfalse w).mp hr
  · intro hw
    exact ⟨true, rfl, (hfalse w).mpr hw⟩

/-- Helper for all-final automata: from any accepting trace of a non-empty word `w`,
the first step that reads a non-empty pair `(x, y)` produces an accepted non-empty word `x ++ y`
such that `x <+: w`, `y <:+ w`, `x.length ≤ A.maxReadLen`, and `y.length ≤ A.maxReadLen`. -/
theorem exists_first_nonempty_step_of_isAllFinal {T : Type u} {Q : Type v}
    (A : SensingWKAutomaton T Q) (hF : A.IsAllFinal) {w : List T} (hw : w ∈ A.language)
    (hwNe : w ≠ []) :
    ∃ (x y : List T) (q₁ : Q),
      (x ≠ [] ∨ y ≠ []) ∧ x <+: w ∧ y <:+ w ∧
      x.length ≤ A.maxReadLen ∧ y.length ≤ A.maxReadLen ∧
      (∃ q : Q, q₁ ∈ A.step q x y) ∧ x ++ y ∈ A.language := by
  obtain ⟨qF, _, n, X, Y, htr, hwEq⟩ := (A.mem_language_iff_exists_trace w).mp hw
  have haux : ∀ {m : ℕ} {q q₂ : Q} {X' Y' : List T},
      A.Trace m q X' Y' q₂ → A.Reaches (A.start, X' ++ Y') (q, X' ++ Y') →
      X' ++ Y' ≠ [] →
      ∃ (x y : List T) (q₁ : Q),
        (x ≠ [] ∨ y ≠ []) ∧ x <+: X' ++ Y' ∧ y <:+ X' ++ Y' ∧
        x.length ≤ A.maxReadLen ∧ y.length ≤ A.maxReadLen ∧
        (∃ q₀ : Q, q₁ ∈ A.step q₀ x y) ∧ x ++ y ∈ A.language := by
    intro m q q₂ X' Y' h
    induction h with
    | nil _ =>
      intro _ hne
      exact False.elim (hne rfl)
    | @cons k q₀ q' q'' x y Xr Yr hstep hrest ih =>
      intro hreachPre hne
      by_cases hemp : x = [] ∧ y = []
      · rcases hemp with ⟨rfl, rfl⟩
        simp only [List.nil_append, List.append_nil] at hreachPre hne ⊢
        exact ih (hreachPre.tail (SensingWKAutomaton.Step.mk hstep
          (by simp only [List.nil_append, List.append_nil]))) hne
      · have hxyNe : x ≠ [] ∨ y ≠ [] := by
          by_contra hc
          push Not at hc
          exact hemp hc
        have hpref : x <+: (x ++ Xr) ++ (Yr ++ y) :=
          ⟨Xr ++ (Yr ++ y), by simp only [List.append_assoc]⟩
        have hsuff : y <:+ (x ++ Xr) ++ (Yr ++ y) :=
          ⟨(x ++ Xr) ++ Yr, by simp only [List.append_assoc]⟩
        have hacc : x ++ y ∈ A.language := by
          obtain ⟨m₀, X₀, Y₀, htr₀, hlen₀⟩ := A.exists_trace_of_reaches hreachPre
          have hX0Y0 : X₀ = [] ∧ Y₀ = [] := by
            have hl := congrArg List.length hlen₀
            simp only [List.length_append] at hl
            exact ⟨List.eq_nil_of_length_eq_zero (by omega),
              List.eq_nil_of_length_eq_zero (by omega)⟩
          rcases hX0Y0 with ⟨rfl, rfl⟩
          have hreachEps : A.Reaches (A.start, x ++ y) (q₀, x ++ y) := by
            simpa only [List.nil_append, List.append_nil] using htr₀.reaches (x ++ y)
          rw [A.mem_language_iff]
          refine ⟨q', A.isAllFinal_iff.mp hF ▸ Set.mem_univ q', ?_⟩
          exact hreachEps.tail (SensingWKAutomaton.Step.mk hstep
            (by simp only [List.append_nil]))
        exact ⟨x, y, q', hxyNe, hpref, hsuff, A.length_left_le_maxReadLen hstep,
          A.length_right_le_maxReadLen hstep, ⟨q₀, hstep⟩, hacc⟩
  subst hwEq
  exact haux htr Relation.ReflTransGen.refl hwNe

/-- **Section 4.2, Lemma 2 (`lm-bab`, `main.tex:518-525`)**:
For `a ≠ b`, the regular language $b^* a b^*$ is not accepted by any `qDF` (in fact any
all-final) sensing $5' \to 3'$ WK automaton, even modulo the empty word. -/
theorem langBab_not_mem_qDFLang_modEmpty {T : Type u} {a b : T} (hab : a ≠ b) :
    langBab a b ∉ modEmptyClass (qDFLang T) := by
  rw [mem_modEmptyClass_iff]
  rintro ⟨L, hLqdf, heq⟩
  rw [mem_qDFLang_iff] at hLqdf
  rcases hLqdf with ⟨Q, _, A, hqdf, rfl⟩
  have hF : A.IsAllFinal := (A.isQDF_iff.mp hqdf).2
  let k := A.maxReadLen
  let w := List.replicate (2 * k + 1) b ++ [a] ++ List.replicate (2 * k + 1) b
  have hwNe : w ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [w, List.length_append, List.length_replicate, List.length_singleton,
      List.length_nil] at hl
    omega
  have hwA : w ∈ A.language :=
    (langEquivModEmpty_iff.mp heq w hwNe).mp ⟨2 * k + 1, 2 * k + 1, rfl⟩
  obtain ⟨x, y, _, hxyNe, hpref, hsuff, hxlen, hylen, _, hxyA⟩ :=
    exists_first_nonempty_step_of_isAllFinal A hF hwA hwNe
  have hx_all_b : ∀ c ∈ x, c = b := by
    have htake := congrArg (List.take x.length) hpref.choose_spec
    dsimp only [w] at htake
    have hle : x.length ≤ (List.replicate (2 * k + 1) b).length := by
      simp only [List.length_replicate]; omega
    rw [List.take_left, List.append_assoc, List.take_append_of_le_length hle] at htake
    intro c hc
    have hc' : c ∈ (List.replicate (2 * k + 1) b).take x.length := htake ▸ hc
    exact List.eq_of_mem_replicate (List.mem_of_mem_take hc')
  have hy_all_b : ∀ c ∈ y, c = b := by
    have hrev : y.reverse <+: w.reverse := List.reverse_prefix.mpr hsuff
    have hwrev : w.reverse =
        List.replicate (2 * k + 1) b ++ [a] ++ List.replicate (2 * k + 1) b := by
      simp only [w, List.reverse_append, List.reverse_replicate, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.append_assoc]
    rw [hwrev] at hrev
    have htake := congrArg (List.take y.reverse.length) hrev.choose_spec
    have hle : y.reverse.length ≤ (List.replicate (2 * k + 1) b).length := by
      simp only [List.length_reverse, List.length_replicate]; omega
    rw [List.take_left, List.append_assoc, List.take_append_of_le_length hle] at htake
    intro c hc
    have hc' : c ∈ (List.replicate (2 * k + 1) b).take y.reverse.length :=
      htake ▸ List.mem_reverse.mpr hc
    exact List.eq_of_mem_replicate (List.mem_of_mem_take hc')
  have hxy_ne_nil : x ++ y ≠ [] := by
    intro h
    rcases List.append_eq_nil_iff.mp h with ⟨hx0, hy0⟩
    rcases hxyNe with h1 | h2
    · exact h1 hx0
    · exact h2 hy0
  obtain ⟨m, n, hmn⟩ := (langEquivModEmpty_iff.mp heq (x ++ y) hxy_ne_nil).mpr hxyA
  have ha_mem : a ∈ x ++ y := by
    rw [hmn]
    simp only [List.mem_append, List.mem_singleton, true_or, or_true]
  rcases List.mem_append.mp ha_mem with hax | hay
  · exact hab (hx_all_b a hax)
  · exact hab (hy_all_b a hay)

/-- **Section 4.2, Lemma 2 (exact form, `lm-bab`, `main.tex:518-525`)**:
For `a ≠ b`, $b^* a b^* \notin L(\mathrm{qDF})$. -/
theorem langBab_not_mem_qDFLang {T : Type u} {a b : T} (hab : a ≠ b) :
    langBab a b ∉ qDFLang T :=
  fun h ↦ langBab_not_mem_qDFLang_modEmpty hab
    (mem_modEmptyClass_iff.mpr ⟨langBab a b, h, langEquivModEmpty_iff.mpr fun _ _ ↦ Iff.rfl⟩)

end Papers.arxiv_2208_14730
