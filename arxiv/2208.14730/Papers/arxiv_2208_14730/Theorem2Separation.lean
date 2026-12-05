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
public import Papers.arxiv_2208_14730.MainSeparations
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic

/-!
# Theorem 2 & Corollary 1 Witness (`LIN \ qD` and Non-Closure Under Union)

This module formalizes the separating language
$L = \{a^n b^n \mid n \ge 0\} \cup \{a^n b^{2n} \mid n \ge 0\}$ of Section 4, Theorem 2 and
Corollary 1 of Benedek Nagy, *Quasi-deterministic $5' \to 3'$ Watson-Crick Automata*
(`arXiv:2208.14730`, `main.tex:372-411`):

- `langAnB2n_mem_qDNLang`: $\{a^n b^{2n} \mid n \ge 0\} \in L(\mathrm{qDN}) \subseteq
  L(\mathrm{qD})$.
- `langAnBnOrAnB2n_mem_linLang`: $L \in \mathrm{LIN}$.
- `langAnBnOrAnB2n_not_mem_qDLang_modEmpty` and `langAnBnOrAnB2n_not_mem_qDLang`:
  $L \notin L(\mathrm{qD})$ (even modulo the empty word), yielding both `qD ⊊ LIN` (Theorem 2) and
  non-closure of `qD` under union (Corollary 1).
-/

public section

namespace Papers.arxiv_2208_14730

universe u

/-- The language $\{a^n b^{2n} \mid n \ge 0\}$. -/
def langAnB2n {T : Type u} (a b : T) : Language T :=
  {w : List T | ∃ n : ℕ, w = List.replicate n a ++ List.replicate (2 * n) b}

/-- $\{a^n b^{2n} \mid n \ge 0\}$ is accepted by a 1-state `qDN` sensing $5' \to 3'$ WK automaton
with a single transition `(a, bb)`. -/
theorem langAnB2n_mem_qDNLang {T : Type u} (a b : T) : langAnB2n a b ∈ qDNLang T := by
  classical
  let A : SensingWKAutomaton T Unit :=
    { start := ()
      accept := Set.univ
      step := fun _ u v ↦ if u = [a] ∧ v = [b, b] then Set.univ else ∅
      finite_support := by
        refine (Set.finite_singleton ((), [a], [b, b])).subset ?_
        rintro ⟨q, u, v⟩ hne
        cases q
        change Set.Nonempty (if u = [a] ∧ v = [b, b] then (Set.univ : Set Unit) else ∅) at hne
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
        X' = List.replicate m a ∧ Y' = List.replicate (2 * m) b := by
      intro m q₁ q₂ X' Y' h
      induction h with
      | nil _ => exact ⟨rfl, rfl⟩
      | @cons k _ _ _ x y Xr Yr hstep _ ih =>
        dsimp only [A] at hstep
        split_ifs at hstep with h1
        · rcases h1 with ⟨rfl, rfl⟩
          rcases ih with ⟨rfl, rfl⟩
          refine ⟨by rw [List.replicate_succ, List.singleton_append], ?_⟩
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.replicate_succ',
            List.replicate_succ', List.append_assoc]
          rfl
        · exact False.elim hstep
    obtain ⟨rfl, rfl⟩ := hxy htr
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    refine ⟨(), Set.mem_univ (), n, List.replicate n a, List.replicate (2 * n) b, ?_, rfl⟩
    induction n with
    | zero => exact SensingWKAutomaton.Trace.nil ()
    | succ k ih =>
      have hstep : () ∈ A.step () [a] [b, b] := by
        simp only [A, and_self, ↓reduceIte, Set.mem_univ]
      have htr := SensingWKAutomaton.Trace.cons hstep ih
      have hrep : List.replicate (2 * k) b ++ [b, b] = List.replicate (2 * (k + 1)) b := by
        rw [show ([b, b] : List T) = [b] ++ [b] from rfl, ← List.append_assoc,
          ← List.replicate_succ', ← List.replicate_succ']
        have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [this]
      rw [List.singleton_append, ← List.replicate_succ, hrep] at htr
      exact htr

/-- The linear language $L = \{a^n b^n \mid n \ge 0\} \cup \{a^n b^{2n} \mid n \ge 0\}$ of
Theorem 2 (`main.tex:379`) and Corollary 1. -/
def langAnBnOrAnB2n {T : Type u} (a b : T) : Language T :=
  langAnBn a b + langAnB2n a b

/-- `langAnBnOrAnB2n` is the language union (`+`) of `langAnBn` and `langAnB2n`. -/
theorem langAnBnOrAnB2n_eq_add {T : Type u} (a b : T) :
    langAnBnOrAnB2n a b = langAnBn a b + langAnB2n a b := by
  rfl

/-- Membership characterization for `langAnBnOrAnB2n`. -/
theorem mem_langAnBnOrAnB2n_iff {T : Type u} (a b : T) (w : List T) :
    w ∈ langAnBnOrAnB2n a b ↔ w ∈ langAnBn a b ∨ w ∈ langAnB2n a b := by
  rw [langAnBnOrAnB2n, Language.mem_add]

private inductive UnionState : Type
  | init
  | eq
  | dbl
  deriving DecidableEq

private instance : Fintype UnionState where
  elems := {.init, .eq, .dbl}
  complete x := by cases x <;> decide

/-- **Section 4, Theorem 2 (membership in `LIN`, `main.tex:379`)**:
$\{a^n b^n \mid n \ge 0\} \cup \{a^n b^{2n} \mid n \ge 0\} \in \mathrm{LIN}$. -/
theorem langAnBnOrAnB2n_mem_linLang {T : Type u} (a b : T) :
    langAnBnOrAnB2n a b ∈ linLang T := by
  classical
  let A : SensingWKAutomaton T UnionState :=
    { start := .init
      accept := {.eq, .dbl}
      step := fun s u v ↦ match s with
        | .init => if u = [] ∧ v = [] then {.eq, .dbl} else ∅
        | .eq => if u = [a] ∧ v = [b] then {.eq} else ∅
        | .dbl => if u = [a] ∧ v = [b, b] then {.dbl} else ∅
      finite_support := by
        let S : Set (UnionState × List T × List T) :=
          {(.init, [], []), (.eq, [a], [b]), (.dbl, [a], [b, b])}
        have hfin : S.Finite :=
          Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
        refine hfin.subset ?_
        rintro ⟨s, u, v⟩ hne
        cases s with
        | init =>
          change Set.Nonempty
            (if u = [] ∧ v = [] then ({.eq, .dbl} : Set UnionState) else ∅) at hne
          split_ifs at hne with h1
          · rcases h1 with ⟨rfl, rfl⟩; exact Or.inl rfl
          · exact False.elim (Set.not_nonempty_empty hne)
        | eq =>
          change Set.Nonempty (if u = [a] ∧ v = [b] then ({.eq} : Set UnionState) else ∅) at hne
          split_ifs at hne with h1
          · rcases h1 with ⟨rfl, rfl⟩; exact Or.inr (Or.inl rfl)
          · exact False.elim (Set.not_nonempty_empty hne)
        | dbl =>
          change Set.Nonempty
            (if u = [a] ∧ v = [b, b] then ({.dbl} : Set UnionState) else ∅) at hne
          split_ifs at hne with h1
          · rcases h1 with ⟨rfl, rfl⟩; exact Or.inr (Or.inr rfl)
          · exact False.elim (Set.not_nonempty_empty hne) }
  rw [mem_linLang_iff]
  refine ⟨UnionState, inferInstance, A, ?_⟩
  have htr_eq : ∀ {m : ℕ} {q₁ q₂ : UnionState} {X Y : List T}, A.Trace m q₁ X Y q₂ →
      q₁ = .eq → q₂ = .eq ∧ X = List.replicate m a ∧ Y = List.replicate m b := by
    intro m q₁ q₂ X Y h
    induction h with
    | nil _ => rintro rfl; exact ⟨rfl, rfl, rfl⟩
    | @cons k q q' q'' x y Xr Yr hstep _ ih =>
      rintro rfl
      dsimp only [A] at hstep
      split_ifs at hstep with h1
      · rcases h1 with ⟨rfl, rfl⟩
        have hq' : q' = .eq := hstep
        obtain ⟨rfl, rfl, rfl⟩ := ih hq'
        exact ⟨rfl, by rw [List.replicate_succ, List.singleton_append],
          by rw [List.replicate_succ']⟩
      · exact False.elim hstep
  have htr_dbl : ∀ {m : ℕ} {q₁ q₂ : UnionState} {X Y : List T}, A.Trace m q₁ X Y q₂ →
      q₁ = .dbl → q₂ = .dbl ∧ X = List.replicate m a ∧ Y = List.replicate (2 * m) b := by
    intro m q₁ q₂ X Y h
    induction h with
    | nil _ => rintro rfl; exact ⟨rfl, rfl, rfl⟩
    | @cons k q q' q'' x y Xr Yr hstep _ ih =>
      rintro rfl
      dsimp only [A] at hstep
      split_ifs at hstep with h1
      · rcases h1 with ⟨rfl, rfl⟩
        have hq' : q' = .dbl := hstep
        obtain ⟨rfl, rfl, rfl⟩ := ih hq'
        refine ⟨rfl, by rw [List.replicate_succ, List.singleton_append], ?_⟩
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.replicate_succ',
          List.replicate_succ', List.append_assoc]
        rfl
      · exact False.elim hstep
  ext w
  rw [A.mem_language_iff_exists_trace, mem_langAnBnOrAnB2n_iff, mem_langAnBn_iff]
  constructor
  · rintro ⟨qF, hqF, n, X, Y, htr, rfl⟩
    cases htr with
    | nil _ =>
      rcases hqF with h | h <;> cases h
    | @cons m _ q₁ _ x y Xr Yr hstep hrest =>
      dsimp only [A] at hstep
      split_ifs at hstep with h0
      · rcases h0 with ⟨rfl, rfl⟩
        simp only [List.nil_append, List.append_nil]
        rcases hstep with rfl | rfl
        · obtain ⟨_, rfl, rfl⟩ := htr_eq hrest rfl
          exact Or.inl ⟨m, rfl⟩
        · obtain ⟨_, rfl, rfl⟩ := htr_dbl hrest rfl
          exact Or.inr ⟨m, rfl⟩
      · exact False.elim hstep
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · have hloop : ∀ m : ℕ, A.Trace m .eq (List.replicate m a) (List.replicate m b) .eq := by
        intro m
        induction m with
        | zero => exact SensingWKAutomaton.Trace.nil UnionState.eq
        | succ k ih =>
          have hst : UnionState.eq ∈ A.step .eq [a] [b] := by
            simp only [A, and_self, ↓reduceIte, Set.mem_singleton_iff]
          have h := SensingWKAutomaton.Trace.cons hst ih
          rw [List.singleton_append, ← List.replicate_succ, ← List.replicate_succ'] at h
          exact h
      have hst0 : UnionState.eq ∈ A.step .init [] [] := by
        simp only [A, and_self, ↓reduceIte, Set.mem_insert_iff, true_or]
      refine ⟨.eq, Or.inl rfl, n + 1, List.replicate n a, List.replicate n b, ?_, rfl⟩
      simpa only [List.nil_append, List.append_nil] using
        SensingWKAutomaton.Trace.cons hst0 (hloop n)
    · have hloop : ∀ m : ℕ,
          A.Trace m .dbl (List.replicate m a) (List.replicate (2 * m) b) .dbl := by
        intro m
        induction m with
        | zero => exact SensingWKAutomaton.Trace.nil UnionState.dbl
        | succ k ih =>
          have hst : UnionState.dbl ∈ A.step .dbl [a] [b, b] := by
            simp only [A, and_self, ↓reduceIte, Set.mem_singleton_iff]
          have h := SensingWKAutomaton.Trace.cons hst ih
          have hrep : List.replicate (2 * k) b ++ [b, b] = List.replicate (2 * (k + 1)) b := by
            rw [show ([b, b] : List T) = [b] ++ [b] from rfl, ← List.append_assoc,
              ← List.replicate_succ', ← List.replicate_succ']
            have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
            rw [this]
          rw [List.singleton_append, ← List.replicate_succ, hrep] at h
          exact h
      have hst0 : UnionState.dbl ∈ A.step .init [] [] := by
        simp only [A, and_self, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff, or_true]
      refine ⟨.dbl, Or.inr rfl, n + 1, List.replicate n a, List.replicate (2 * n) b, ?_, rfl⟩
      simpa only [List.nil_append, List.append_nil] using
        SensingWKAutomaton.Trace.cons hst0 (hloop n)

/-- **Section 4, Theorem 2 (non-membership in `qD`, `main.tex:372-404`)**:
For `a ≠ b`, $\{a^n b^n \mid n \ge 0\} \cup \{a^n b^{2n} \mid n \ge 0\}$ is not accepted by any
quasi-deterministic sensing $5' \to 3'$ WK automaton (`qD`), even modulo the empty word. -/
theorem langAnBnOrAnB2n_not_mem_qDLang_modEmpty {T : Type u} {a b : T} (hab : a ≠ b) :
    langAnBnOrAnB2n a b ∉ modEmptyClass (qDLang T) := by
  rw [mem_modEmptyClass_iff]
  rintro ⟨L, hLqd, heq⟩
  rw [mem_qDLang_iff] at hLqd
  rcases hLqd with ⟨Q, hfin, A, hqd, rfl⟩
  let k := Fintype.card Q
  let r := A.maxReadLen
  have hkpos : 0 < k := Fintype.card_pos_iff.mpr ⟨A.start⟩
  have hrpos : 0 < r := by
    have habMem : [a, b] ∈ langAnBnOrAnB2n a b :=
      (mem_langAnBnOrAnB2n_iff a b [a, b]).mpr (Or.inl ((mem_langAnBn_iff a b [a, b]).mpr ⟨1, rfl⟩))
    have habA : [a, b] ∈ A.language :=
      (langEquivModEmpty_iff.mp heq [a, b] (List.cons_ne_nil a [b])).mp habMem
    exact maxReadLen_pos_of_mem_nonempty A habA (List.cons_ne_nil a [b])
  have hr_le_kr : r ≤ k * r := Nat.le_mul_of_pos_left r hkpos
  let N := k * r + 2 * r + 1
  let u := List.replicate N a ++ List.replicate N b
  let v := List.replicate N a ++ List.replicate (2 * N) b
  have huNe : u ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [u, List.length_append, List.length_replicate, List.length_nil, N] at hl
    omega
  have hvNe : v ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [v, List.length_append, List.length_replicate, List.length_nil, N] at hl
    omega
  have huA : u ∈ A.language :=
    (langEquivModEmpty_iff.mp heq u huNe).mp
      ((mem_langAnBnOrAnB2n_iff a b u).mpr (Or.inl ((mem_langAnBn_iff a b u).mpr ⟨N, rfl⟩)))
  have hvA : v ∈ A.language :=
    (langEquivModEmpty_iff.mp heq v hvNe).mp
      ((mem_langAnBnOrAnB2n_iff a b v).mpr (Or.inr ⟨N, rfl⟩))
  obtain ⟨nu, Ru, hRu0, hRun, huEq, hRumin⟩ := exists_min_accept_traceRun A huA
  obtain ⟨qFv, hqFv, nv, Xv, Yv, htrv, hvEq0⟩ := (A.mem_language_iff_exists_trace v).mp hvA
  obtain ⟨Rv, hRv0, hRvn, hXv, hYv⟩ := exists_traceRun_of_trace htrv
  have hvEq : v = Rv.leftSeg 0 nv (by omega) ++ Rv.rightSeg 0 nv (by omega) := by
    rw [hvEq0, hXv, hYv]
  have hnu_gt : k < nu := by
    have hl := congrArg List.length huEq
    have hL : (Ru.leftSeg 0 nu (by omega)).length ≤ nu * r := Ru.leftSeg_length_le 0 nu (by omega)
    have hR : (Ru.rightSeg 0 nu (by omega)).length ≤ nu * r := Ru.rightSeg_length_le 0 nu (by omega)
    simp only [u, List.length_append, List.length_replicate, N] at hl
    exact Nat.lt_of_mul_lt_mul_right (by omega : k * r < nu * r)
  have hnv_gt : k < nv := by
    have hl := congrArg List.length hvEq
    have hL : (Rv.leftSeg 0 nv (by omega)).length ≤ nv * r := Rv.leftSeg_length_le 0 nv (by omega)
    have hR : (Rv.rightSeg 0 nv (by omega)).length ≤ nv * r := Rv.rightSeg_length_le 0 nv (by omega)
    simp only [v, List.length_append, List.length_replicate, N] at hl
    exact Nat.lt_of_mul_lt_mul_right (by omega : k * r < nv * r)
  -- By quasi-determinism, `Ru` and `Rv` visit the same state sequence for the first `k` steps
  have hstates : ∀ (t : ℕ) (ht : t ≤ k), Ru.qs ⟨t, by omega⟩ = Rv.qs ⟨t, by omega⟩ := by
    intro t
    induction t with
    | zero => intro _; exact hRu0.trans hRv0.symm
    | succ t ih =>
      intro ht
      have hqt := ih (by omega)
      have hu_decomp : Ru.leftSeg 0 t (by omega) ++
          (Ru.leftSeg t (nu - t) (by omega) ++ Ru.rightSeg t (nu - t) (by omega)) ++
          Ru.rightSeg 0 t (by omega) = u := by
        have h1 : t + (nu - t) = nu := by omega
        have hL' : Ru.leftSeg 0 nu (by omega) =
            Ru.leftSeg 0 t (by omega) ++ Ru.leftSeg t (nu - t) (by omega) := by
          simpa only [h1, Nat.zero_add] using Ru.leftSeg_add 0 t (nu - t) (by omega)
        have hR' : Ru.rightSeg 0 nu (by omega) =
            Ru.rightSeg t (nu - t) (by omega) ++ Ru.rightSeg 0 t (by omega) := by
          simpa only [h1, Nat.zero_add] using Ru.rightSeg_add 0 t (nu - t) (by omega)
        rw [huEq, hL', hR']
        simp only [List.append_assoc]
      have hv_decomp : Rv.leftSeg 0 t (by omega) ++
          (Rv.leftSeg t (nv - t) (by omega) ++ Rv.rightSeg t (nv - t) (by omega)) ++
          Rv.rightSeg 0 t (by omega) = v := by
        have h1 : t + (nv - t) = nv := by omega
        have hL' : Rv.leftSeg 0 nv (by omega) =
            Rv.leftSeg 0 t (by omega) ++ Rv.leftSeg t (nv - t) (by omega) := by
          simpa only [h1, Nat.zero_add] using Rv.leftSeg_add 0 t (nv - t) (by omega)
        have hR' : Rv.rightSeg 0 nv (by omega) =
            Rv.rightSeg t (nv - t) (by omega) ++ Rv.rightSeg 0 t (by omega) := by
          simpa only [h1, Nat.zero_add] using Rv.rightSeg_add 0 t (nv - t) (by omega)
        rw [hvEq, hL', hR']
        simp only [List.append_assoc]
      have hLu_le : (Ru.leftSeg 0 t (by omega)).length ≤ t * r :=
        Ru.leftSeg_length_le 0 t (by omega)
      have hRu_le : (Ru.rightSeg 0 t (by omega)).length ≤ t * r :=
        Ru.rightSeg_length_le 0 t (by omega)
      have hLv_le : (Rv.leftSeg 0 t (by omega)).length ≤ t * r :=
        Rv.leftSeg_length_le 0 t (by omega)
      have hRv_le : (Rv.rightSeg 0 t (by omega)).length ≤ t * r :=
        Rv.rightSeg_length_le 0 t (by omega)
      have htr_le : t * r ≤ k * r := Nat.mul_le_mul_right r (by omega)
      obtain ⟨_, _, hMu⟩ := replicate_a_b_split hu_decomp (by omega) (by omega)
      obtain ⟨_, _, hMv⟩ := replicate_a_b_split hv_decomp (by omega) (by omega)
      have hstepU := Ru.step_mem ⟨t, by omega⟩
      have hstepV := Rv.step_mem ⟨t, by omega⟩
      have hMu_step : Ru.xs ⟨t, by omega⟩ ++
          (Ru.leftSeg (t + 1) (nu - (t + 1)) (by omega) ++
            Ru.rightSeg (t + 1) (nu - (t + 1)) (by omega)) ++
          Ru.ys ⟨t, by omega⟩ =
          List.replicate (N - (Ru.leftSeg 0 t (by omega)).length) a ++
          List.replicate (N - (Ru.rightSeg 0 t (by omega)).length) b := by
        rw [← hMu]
        have hLu1 : Ru.leftSeg t (nu - t) (by omega) =
            Ru.xs ⟨t, by omega⟩ ++ Ru.leftSeg (t + 1) (nu - (t + 1)) (by omega) :=
          (Ru.leftSeg_congr rfl (by omega) (by omega) (by omega)).trans
            (Ru.leftSeg_succ t (nu - (t + 1)) (by omega))
        have hRu1 : Ru.rightSeg t (nu - t) (by omega) =
            Ru.rightSeg (t + 1) (nu - (t + 1)) (by omega) ++ Ru.ys ⟨t, by omega⟩ :=
          (Ru.rightSeg_congr rfl (by omega) (by omega) (by omega)).trans
            (Ru.rightSeg_succ t (nu - (t + 1)) (by omega))
        rw [hLu1, hRu1]
        simp only [List.append_assoc]
      have hxu_le : (Ru.xs ⟨t, by omega⟩).length ≤ r := A.length_left_le_maxReadLen hstepU
      have hyu_le : (Ru.ys ⟨t, by omega⟩).length ≤ r := A.length_right_le_maxReadLen hstepU
      obtain ⟨hxu_eq, hyu_eq, _⟩ := replicate_a_b_split hMu_step (by omega) (by omega)
      let Mv := Rv.leftSeg t (nv - t) (by omega) ++ Rv.rightSeg t (nv - t) (by omega)
      have hStep_u_on_Mv : A.Step (Ru.qs ⟨t, by omega⟩, Mv)
          (Ru.qs ⟨t + 1, by omega⟩,
            List.replicate
                (N - (Rv.leftSeg 0 t (by omega)).length - (Ru.xs ⟨t, by omega⟩).length) a
              ++ List.replicate
                (2 * N - (Rv.rightSeg 0 t (by omega)).length -
                  (Ru.ys ⟨t, by omega⟩).length) b) := by
        refine SensingWKAutomaton.Step.mk hstepU ?_
        dsimp only [Mv]
        rw [hMv]
        have ha1 : N - (Rv.leftSeg 0 t (by omega)).length =
            (Ru.xs ⟨t, by omega⟩).length +
              (N - (Rv.leftSeg 0 t (by omega)).length - (Ru.xs ⟨t, by omega⟩).length) := by
          omega
        have hb1 : 2 * N - (Rv.rightSeg 0 t (by omega)).length =
            (2 * N - (Rv.rightSeg 0 t (by omega)).length - (Ru.ys ⟨t, by omega⟩).length) +
              (Ru.ys ⟨t, by omega⟩).length := by
          omega
        conv_lhs => rw [ha1, hb1, List.replicate_add, List.replicate_add]
        rw [← hxu_eq, ← hyu_eq]
        simp only [List.append_assoc]
      have hStep_v_on_Mv : A.Step (Ru.qs ⟨t, by omega⟩, Mv)
          (Rv.qs ⟨t + 1, by omega⟩,
            Rv.leftSeg (t + 1) (nv - (t + 1)) (by omega) ++
              Rv.rightSeg (t + 1) (nv - (t + 1)) (by omega)) := by
        refine SensingWKAutomaton.Step.mk (by rw [hqt]; exact hstepV) ?_
        dsimp only [Mv]
        have hLv1 : Rv.leftSeg t (nv - t) (by omega) =
            Rv.xs ⟨t, by omega⟩ ++ Rv.leftSeg (t + 1) (nv - (t + 1)) (by omega) :=
          (Rv.leftSeg_congr rfl (by omega) (by omega) (by omega)).trans
            (Rv.leftSeg_succ t (nv - (t + 1)) (by omega))
        have hRv1 : Rv.rightSeg t (nv - t) (by omega) =
            Rv.rightSeg (t + 1) (nv - (t + 1)) (by omega) ++ Rv.ys ⟨t, by omega⟩ :=
          (Rv.rightSeg_congr rfl (by omega) (by omega) (by omega)).trans
            (Rv.rightSeg_succ t (nv - (t + 1)) (by omega))
        rw [hLv1, hRv1]
        simp only [List.append_assoc]
      exact (A.isQuasiDeterministic_iff.mp hqd) _ _ _ _ _ _ hStep_u_on_Mv hStep_v_on_Mv
  -- Pigeonhole on the first `k + 1` states of `Ru`
  let f : Fin (k + 1) → Q := fun i ↦ Ru.qs ⟨i.1, by omega⟩
  have hcard : Fintype.card Q < Fintype.card (Fin (k + 1)) := by
    simp only [Fintype.card_fin, k]; omega
  obtain ⟨a₁, a₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have horder : ∃ (t₁ t₂ : ℕ), ∃ (ht1 : t₁ < t₂) (ht2 : t₂ ≤ k),
      Ru.qs ⟨t₁, by omega⟩ = Ru.qs ⟨t₂, by omega⟩ := by
    have ha1 := a₁.isLt
    have ha2 := a₂.isLt
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨a₁.1, a₂.1, hlt, by omega, hfeq⟩
    · exact ⟨a₂.1, a₁.1, hgt, by omega, hfeq.symm⟩
  obtain ⟨t₁, t₂, ht12, ht2k, hqt12⟩ := horder
  let X1u := Ru.leftSeg 0 t₁ (by omega)
  let Y1u := Ru.rightSeg 0 t₁ (by omega)
  let Xc := Ru.leftSeg t₁ (t₂ - t₁) (by omega)
  let Yc := Ru.rightSeg t₁ (t₂ - t₁) (by omega)
  let X2u := Ru.leftSeg t₂ (nu - t₂) (by omega)
  let Y2u := Ru.rightSeg t₂ (nu - t₂) (by omega)
  have hXcYc_ne : Xc ≠ [] ∨ Yc ≠ [] := hRumin t₁ t₂ ht12 (by omega) hqt12
  have hLu_t12 : Ru.leftSeg 0 nu (by omega) = X1u ++ Xc ++ X2u := by
    have h1 := Ru.leftSeg_add 0 t₂ (nu - t₂) (by omega)
    have h2 := Ru.leftSeg_add 0 t₁ (t₂ - t₁) (by omega)
    have e1 : t₂ + (nu - t₂) = nu := by omega
    have e2 : t₁ + (t₂ - t₁) = t₂ := by omega
    have h1' : Ru.leftSeg 0 nu (by omega) = Ru.leftSeg 0 t₂ (by omega) ++ X2u := by
      simpa only [e1, Nat.zero_add] using h1
    have h2' : Ru.leftSeg 0 t₂ (by omega) = X1u ++ Xc := by
      simpa only [e2, Nat.zero_add] using h2
    rw [h1', h2']
  have hRu_t12 : Ru.rightSeg 0 nu (by omega) = Y2u ++ Yc ++ Y1u := by
    have h1 := Ru.rightSeg_add 0 t₂ (nu - t₂) (by omega)
    have h2 := Ru.rightSeg_add 0 t₁ (t₂ - t₁) (by omega)
    have e1 : t₂ + (nu - t₂) = nu := by omega
    have e2 : t₁ + (t₂ - t₁) = t₂ := by omega
    have h1' : Ru.rightSeg 0 nu (by omega) = Y2u ++ Ru.rightSeg 0 t₂ (by omega) := by
      simpa only [e1, Nat.zero_add] using h1
    have h2' : Ru.rightSeg 0 t₂ (by omega) = Yc ++ Y1u := by
      simpa only [e2, Nat.zero_add] using h2
    rw [h1', h2', List.append_assoc]
  have hLt2_le : (X1u ++ Xc).length ≤ k * r := by
    have h2 := Ru.leftSeg_add 0 t₁ (t₂ - t₁) (by omega)
    have e2 : t₁ + (t₂ - t₁) = t₂ := by omega
    have h2' : Ru.leftSeg 0 t₂ (by omega) = X1u ++ Xc := by
      simpa only [e2, Nat.zero_add] using h2
    rw [← h2']
    exact (Ru.leftSeg_length_le 0 t₂ (by omega)).trans (Nat.mul_le_mul_right r ht2k)
  have hRt2_le : (Yc ++ Y1u).length ≤ k * r := by
    have h2 := Ru.rightSeg_add 0 t₁ (t₂ - t₁) (by omega)
    have e2 : t₁ + (t₂ - t₁) = t₂ := by omega
    have h2' : Ru.rightSeg 0 t₂ (by omega) = Yc ++ Y1u := by
      simpa only [e2, Nat.zero_add] using h2
    rw [← h2']
    exact (Ru.rightSeg_length_le 0 t₂ (by omega)).trans (Nat.mul_le_mul_right r ht2k)
  have hu_split : (X1u ++ Xc) ++ (X2u ++ Y2u) ++ (Yc ++ Y1u) =
      List.replicate N a ++ List.replicate N b := by
    change (X1u ++ Xc) ++ (X2u ++ Y2u) ++ (Yc ++ Y1u) = u
    rw [huEq, hLu_t12, hRu_t12]
    simp only [List.append_assoc]
  obtain ⟨hX1Xc_eq, hYcY1_eq, hM2u⟩ := replicate_a_b_split hu_split (by omega) (by omega)
  have hX1u_eq : X1u = List.replicate X1u.length a := by
    have htake := congrArg (List.take X1u.length) hX1Xc_eq
    rw [List.take_left, List.take_replicate,
      Nat.min_eq_left (by rw [List.length_append]; omega)] at htake
    exact htake
  have hXc_eq : Xc = List.replicate Xc.length a := by
    have hdrop := congrArg (List.drop X1u.length) hX1Xc_eq
    rw [List.drop_left, List.drop_replicate, List.length_append, Nat.add_sub_cancel_left] at hdrop
    exact hdrop
  have hYc_eq : Yc = List.replicate Yc.length b := by
    have htake := congrArg (List.take Yc.length) hYcY1_eq
    rw [List.take_left, List.take_replicate,
      Nat.min_eq_left (by rw [List.length_append]; omega)] at htake
    exact htake
  have hY1u_eq : Y1u = List.replicate Y1u.length b := by
    have hdrop := congrArg (List.drop Yc.length) hYcY1_eq
    rw [List.drop_left, List.drop_replicate, List.length_append, Nat.add_sub_cancel_left] at hdrop
    exact hdrop
  let da := Xc.length
  let db := Yc.length
  have hdapos : 0 < da + db := by
    rcases hXcYc_ne with h1 | h2
    · have := List.length_pos_iff.mpr h1; omega
    · have := List.length_pos_iff.mpr h2; omega
  have hda_le : da ≤ k * r := by rw [List.length_append] at hLt2_le; omega
  have hdb_le : db ≤ k * r := by rw [List.length_append] at hRt2_le; omega
  -- Pump the cycle `(Xc, Yc)` once into `u` to force `da = db > 0`
  have htr_u1 : A.Trace t₁ A.start X1u Y1u (Ru.qs ⟨t₁, by omega⟩) := by
    have h := Ru.traceSeg 0 t₁ (by omega)
    have e0 : (⟨0 + t₁, by omega⟩ : Fin (nu + 1)) = ⟨t₁, by omega⟩ := by ext; dsimp only; omega
    rw [hRu0, e0] at h
    exact h
  have htr_cyc : A.Trace (t₂ - t₁) (Ru.qs ⟨t₁, by omega⟩) Xc Yc (Ru.qs ⟨t₁, by omega⟩) := by
    have h := Ru.traceSeg t₁ (t₂ - t₁) (by omega)
    have e1 : (⟨t₁ + (t₂ - t₁), by omega⟩ : Fin (nu + 1)) = ⟨t₂, by omega⟩ := by
      ext; dsimp only; omega
    rw [e1, ← hqt12] at h
    exact h
  have htr_u2 :
      A.Trace (nu - t₂) (Ru.qs ⟨t₁, by omega⟩) X2u Y2u (Ru.qs ⟨nu, Nat.lt_succ_self nu⟩) := by
    have h := Ru.traceSeg t₂ (nu - t₂) (by omega)
    have e1 : (⟨t₂ + (nu - t₂), by omega⟩ : Fin (nu + 1)) = ⟨nu, Nat.lt_succ_self nu⟩ := by
      ext; dsimp only; omega
    rw [e1, ← hqt12] at h
    exact h
  have htr_u_pump := htr_u1.trans (htr_cyc.trans (htr_cyc.trans htr_u2))
  have hu_pump_A : (X1u ++ (Xc ++ (Xc ++ X2u))) ++ (((Y2u ++ Yc) ++ Yc) ++ Y1u) ∈ A.language :=
    (A.mem_language_iff_exists_trace _).mpr ⟨_, hRun, _, _, _, htr_u_pump, rfl⟩
  have hu_pump_eq : (X1u ++ (Xc ++ (Xc ++ X2u))) ++ (((Y2u ++ Yc) ++ Yc) ++ Y1u) =
      List.replicate (N + da) a ++ List.replicate (N + db) b := by
    have ha_eq : X1u.length + da + da + (N - (X1u ++ Xc).length) = N + da := by
      rw [List.length_append] at hLt2_le ⊢; omega
    have hb_eq : (N - (Yc ++ Y1u).length) + db + db + Y1u.length = N + db := by
      rw [List.length_append] at hRt2_le ⊢; omega
    calc (X1u ++ (Xc ++ (Xc ++ X2u))) ++ (((Y2u ++ Yc) ++ Yc) ++ Y1u)
        = ((X1u ++ Xc) ++ Xc) ++ (X2u ++ Y2u) ++ ((Yc ++ Yc) ++ Y1u) := by
          simp only [List.append_assoc]
      _ = ((List.replicate X1u.length a ++ List.replicate da a) ++ List.replicate da a) ++
            (List.replicate (N - (X1u ++ Xc).length) a ++
              List.replicate (N - (Yc ++ Y1u).length) b) ++
            ((List.replicate db b ++ List.replicate db b) ++ List.replicate Y1u.length b) := by
          conv_lhs => rw [hX1u_eq, hXc_eq, hYc_eq, hY1u_eq, hM2u]
      _ = (((List.replicate X1u.length a ++ List.replicate da a) ++ List.replicate da a) ++
              List.replicate (N - (X1u ++ Xc).length) a) ++
            (((List.replicate (N - (Yc ++ Y1u).length) b ++ List.replicate db b) ++
              List.replicate db b) ++ List.replicate Y1u.length b) := by
          simp only [List.append_assoc]
      _ = List.replicate (N + da) a ++ List.replicate (N + db) b := by
          rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add,
            ← List.replicate_add, ← List.replicate_add, ← List.replicate_add, ha_eq, hb_eq]
  have hu_pump_ne : (X1u ++ (Xc ++ (Xc ++ X2u))) ++ (((Y2u ++ Yc) ++ Yc) ++ Y1u) ≠ [] := by
    intro h0
    have hl := congrArg List.length h0
    rw [hu_pump_eq] at hl
    simp only [List.length_append, List.length_replicate, List.length_nil] at hl
    omega
  have hda_eq_db : da = db := by
    rcases (mem_langAnBnOrAnB2n_iff a b _).mp
        ((langEquivModEmpty_iff.mp heq _ hu_pump_ne).mpr hu_pump_A) with h1 | h2
    · obtain ⟨m', hm'⟩ := (mem_langAnBn_iff a b _).mp h1
      rw [hu_pump_eq] at hm'
      obtain ⟨h1', h2'⟩ := replicate_append_replicate_inj hab hm'
      omega
    · obtain ⟨m', hm'⟩ := h2
      rw [hu_pump_eq] at hm'
      obtain ⟨h1', h2'⟩ := replicate_append_replicate_inj hab hm'
      omega
  have hdapos' : 0 < da := by omega
  -- Now splice the same cycle `(Xc, Yc)` into `Rv` at step `t₁` (where `Rv.qs t₁ = Ru.qs t₁`)
  let X1v := Rv.leftSeg 0 t₁ (by omega)
  let Y1v := Rv.rightSeg 0 t₁ (by omega)
  let X2v := Rv.leftSeg t₁ (nv - t₁) (by omega)
  let Y2v := Rv.rightSeg t₁ (nv - t₁) (by omega)
  have htr_v1 : A.Trace t₁ A.start X1v Y1v (Ru.qs ⟨t₁, by omega⟩) := by
    have h := Rv.traceSeg 0 t₁ (by omega)
    have e0 : (⟨0 + t₁, by omega⟩ : Fin (nv + 1)) = ⟨t₁, by omega⟩ := by ext; dsimp only; omega
    rw [hRv0, e0, ← hstates t₁ (by omega)] at h
    exact h
  have htr_v2 : A.Trace (nv - t₁) (Ru.qs ⟨t₁, by omega⟩) X2v Y2v qFv := by
    have h := Rv.traceSeg t₁ (nv - t₁) (by omega)
    have e1 : (⟨t₁ + (nv - t₁), by omega⟩ : Fin (nv + 1)) = ⟨nv, Nat.lt_succ_self nv⟩ := by
      ext; dsimp only; omega
    rw [e1, hRvn, ← hstates t₁ (by omega)] at h
    exact h
  have htr_v_pump := htr_v1.trans (htr_cyc.trans htr_v2)
  have hv_pump_A : (X1v ++ (Xc ++ X2v)) ++ ((Y2v ++ Yc) ++ Y1v) ∈ A.language :=
    (A.mem_language_iff_exists_trace _).mpr ⟨qFv, hqFv, _, _, _, htr_v_pump, rfl⟩
  have hv_split : X1v ++ (X2v ++ Y2v) ++ Y1v =
      List.replicate N a ++ List.replicate (2 * N) b := by
    have h1 : t₁ + (nv - t₁) = nv := by omega
    have hL' : Rv.leftSeg 0 nv (by omega) = X1v ++ X2v := by
      simpa only [h1, Nat.zero_add] using Rv.leftSeg_add 0 t₁ (nv - t₁) (by omega)
    have hR' : Rv.rightSeg 0 nv (by omega) = Y2v ++ Y1v := by
      simpa only [h1, Nat.zero_add] using Rv.rightSeg_add 0 t₁ (nv - t₁) (by omega)
    change X1v ++ (X2v ++ Y2v) ++ Y1v = v
    rw [hvEq, hL', hR']
    simp only [List.append_assoc]
  have hX1v_le : X1v.length ≤ k * r :=
    (Rv.leftSeg_length_le 0 t₁ (by omega)).trans (Nat.mul_le_mul_right r (by omega))
  have hY1v_le : Y1v.length ≤ k * r :=
    (Rv.rightSeg_length_le 0 t₁ (by omega)).trans (Nat.mul_le_mul_right r (by omega))
  obtain ⟨hX1v_eq, hY1v_eq, hM1v⟩ := replicate_a_b_split hv_split (by omega) (by omega)
  have hv_pump_eq : (X1v ++ (Xc ++ X2v)) ++ ((Y2v ++ Yc) ++ Y1v) =
      List.replicate (N + da) a ++ List.replicate (2 * N + db) b := by
    have ha_eq : X1v.length + da + (N - X1v.length) = N + da := by omega
    have hb_eq : (2 * N - Y1v.length) + db + Y1v.length = 2 * N + db := by omega
    calc (X1v ++ (Xc ++ X2v)) ++ ((Y2v ++ Yc) ++ Y1v)
        = (X1v ++ Xc) ++ (X2v ++ Y2v) ++ (Yc ++ Y1v) := by
          simp only [List.append_assoc]
      _ = (List.replicate X1v.length a ++ List.replicate da a) ++
            (List.replicate (N - X1v.length) a ++ List.replicate (2 * N - Y1v.length) b) ++
            (List.replicate db b ++ List.replicate Y1v.length b) := by
          conv_lhs => rw [hX1v_eq, hXc_eq, hYc_eq, hY1v_eq, hM1v]
      _ = ((List.replicate X1v.length a ++ List.replicate da a) ++
              List.replicate (N - X1v.length) a) ++
            ((List.replicate (2 * N - Y1v.length) b ++ List.replicate db b) ++
              List.replicate Y1v.length b) := by
          simp only [List.append_assoc]
      _ = List.replicate (N + da) a ++ List.replicate (2 * N + db) b := by
          rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add,
            ← List.replicate_add, ha_eq, hb_eq]
  have hv_pump_ne : (X1v ++ (Xc ++ X2v)) ++ ((Y2v ++ Yc) ++ Y1v) ≠ [] := by
    intro h0
    have hl := congrArg List.length h0
    rw [hv_pump_eq] at hl
    simp only [List.length_append, List.length_replicate, List.length_nil] at hl
    omega
  rcases (mem_langAnBnOrAnB2n_iff a b _).mp
      ((langEquivModEmpty_iff.mp heq _ hv_pump_ne).mpr hv_pump_A) with h1 | h2
  · obtain ⟨m', hm'⟩ := (mem_langAnBn_iff a b _).mp h1
    rw [hv_pump_eq] at hm'
    obtain ⟨h1', h2'⟩ := replicate_append_replicate_inj hab hm'
    omega
  · obtain ⟨m', hm'⟩ := h2
    rw [hv_pump_eq] at hm'
    obtain ⟨h1', h2'⟩ := replicate_append_replicate_inj hab hm'
    omega

/-- Exact form of Theorem 2: for `a ≠ b`,
$\{a^n b^n \mid n \ge 0\} \cup \{a^n b^{2n} \mid n \ge 0\} \notin L(\mathrm{qD})$. -/
theorem langAnBnOrAnB2n_not_mem_qDLang {T : Type u} {a b : T} (hab : a ≠ b) :
    langAnBnOrAnB2n a b ∉ qDLang T :=
  fun h ↦ langAnBnOrAnB2n_not_mem_qDLang_modEmpty hab
    (mem_modEmptyClass_iff.mpr ⟨langAnBnOrAnB2n a b, h,
      langEquivModEmpty_iff.mpr fun _ _ ↦ Iff.rfl⟩)

end Papers.arxiv_2208_14730
