module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Carton, Sylvain Perifel,
   "Deterministic pushdown automata can compress some normal sequences", arXiv:2205.00734,
   https://arxiv.org/abs/2205.00734, DOI: https://doi.org/10.46298/lmcs-20(3:15)2024. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00734.Defs
public import Papers.arxiv_2205_00734.Rewriting
public import Papers.arxiv_2205_00734.Transducer
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Output Length Bound in Terms of Unit Blocks (Lemma `lem:output`)

This module formalizes the push/pop matching `f : P₀ → P₁`, short and long edges, maximal
sequences of consecutive popping transitions, and Lemma `lem:output` (`main.tex` lines 371–448)
of Olivier Carton and Sylvain Perifel, *Deterministic pushdown automata can compress some normal
sequences* (`arXiv:2205.00734`):

* `outputFromPops` and `popRunCount`: abstract output-length accounting on a sequence of push/pop
  flags (`false` = push, `true` = pop), proving `3 * (outLen + q_out - q_in) + N ≤ 3 * |w|`.
* `traceEdges`: annotated stack trace pairing each pushed position `p` with its popping position
  `q`, proving that every unit block is an endpoint of a long edge (`p + 1 < q`) and every long
  edge's arrival `q` belongs to a consecutive pop run of length `≥ 2`.
* `tkRun_output_bound_of_reduceWord_nil`: for any balanced word `v` (`reduceWord v = []`) and any
  starting state `q : Fin 2`,
  `6 * (outLen + q_out) + unitBlockCount v ≤ 6 * (v.length + q)`.
* `transducer_output_blockWord_le` and `transducerInfiniteRun_output_blockWord_le` (Lemma
  `lem:output`, `main.tex:424–428`): while reading `w_n w̃_n`, the transducer `𝒯_k` writes at most
  `|w_n w̃_n| - h / 6` symbols where `h = unitBlockCount (w_n w̃_n)`.
-/

public section

namespace Papers.arxiv_2205_00734

/-! ## Step 1: Output-Length Accounting on Push/Pop Flag Sequences -/

/-- Simulates only the control state and output length of `𝒯_k` along a list of push (`false`)
and pop (`true`) decisions. -/
def outputFromPops (q : Fin 2) : List Bool → Fin 2 × ℕ
  | [] => (q, 0)
  | false :: bs =>
    let r := outputFromPops 0 bs
    (r.1, (if q = 0 then 1 else 2) + r.2)
  | true :: bs =>
    if q = 0 then
      outputFromPops 1 bs
    else
      let r := outputFromPops 0 bs
      (r.1, 1 + r.2)

@[simp]
theorem outputFromPops_nil (q : Fin 2) : outputFromPops q [] = (q, 0) := by rfl

theorem outputFromPops_append (q : Fin 2) (bs₁ bs₂ : List Bool) :
    outputFromPops q (bs₁ ++ bs₂) =
      let r₁ := outputFromPops q bs₁
      let r₂ := outputFromPops r₁.1 bs₂
      (r₂.1, r₁.2 + r₂.2) := by
  induction bs₁ generalizing q with
  | nil => simp [outputFromPops]
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [List.cons_append, outputFromPops, ih, Nat.add_assoc]
    | true =>
      fin_cases q <;> simp [outputFromPops, ih, Nat.add_assoc]

theorem outputFromPops_replicate_true (q : Fin 2) (m : ℕ) :
    (outputFromPops q (List.replicate m true)).2 +
      (outputFromPops q (List.replicate m true)).1.val + (m + q.val) / 2 = m + q.val := by
  induction m generalizing q with
  | zero =>
    fin_cases q <;> simp
  | succ m ih =>
    rw [List.replicate_succ]
    rcases (show q = 0 ∨ q = 1 by fin_cases q <;> simp) with rfl | rfl
    · simp only [outputFromPops, ↓reduceIte, Fin.val_zero, Nat.add_zero]
      have h := ih 1
      simp only [Fin.val_one] at h
      omega
    · simp only [outputFromPops, Fin.reduceEq, ↓reduceIte, Fin.val_one]
      have h := ih 0
      simp only [Fin.val_zero, Nat.add_zero] at h
      omega

/-- Number `N` of popping positions (`bs[i]? = some true`) belonging to a consecutive run of at
least two popping transitions (`main.tex` lines 439–440). -/
def popRunCount (bs : List Bool) : ℕ :=
  ((Finset.range bs.length).filter (fun i ↦
    bs[i]? = some true ∧ ((0 < i ∧ bs[i - 1]? = some true) ∨ bs[i + 1]? = some true))).card

@[simp]
theorem popRunCount_nil : popRunCount [] = 0 := by
  simp [popRunCount]

theorem popRunCount_cons_false (bs : List Bool) :
    popRunCount (false :: bs) = popRunCount bs := by
  unfold popRunCount
  refine Finset.card_bij (fun i _ ↦ i - 1) ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hir, htrue, hadj⟩
    rw [Finset.mem_range, List.length_cons] at hir
    cases i with
    | zero => simp at htrue
    | succ j =>
      simp only [Nat.add_sub_cancel, List.getElem?_cons_succ] at htrue hadj ⊢
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htrue, ?_⟩
      rcases hadj with ⟨_, hprev⟩ | hnext
      · cases j with
        | zero => simp at hprev
        | succ j' =>
          left
          exact ⟨Nat.succ_pos _, by simpa using hprev⟩
      · right
        exact hnext
  · intro i₁ hi₁ i₂ hi₂ heq
    have h₁ := (Finset.mem_filter.mp hi₁).2.1
    have h₂ := (Finset.mem_filter.mp hi₂).2.1
    cases i₁ with
    | zero => simp at h₁
    | succ j₁ =>
      cases i₂ with
      | zero => simp at h₂
      | succ j₂ => omega
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjr, htrue, hadj⟩
    rw [Finset.mem_range] at hjr
    refine ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp; omega), ?_, ?_⟩,
      Nat.add_sub_cancel j 1⟩
    · simpa using htrue
    · rcases hadj with ⟨hjpos, hprev⟩ | hnext
      · left
        refine ⟨Nat.succ_pos _, ?_⟩
        cases j with
        | zero => omega
        | succ j' => simpa using hprev
      · right
        simpa using hnext

private theorem popRunCount_replicate_true_append (m : ℕ) (tail : List Bool)
    (htail : tail = [] ∨ ∃ t', tail = false :: t') :
    popRunCount (List.replicate m true ++ tail) =
      (if 2 ≤ m then m else 0) + popRunCount tail := by
  set bs := List.replicate m true ++ tail
  have hhead : ∀ i, i < m → bs[i]? = some true := by
    intro i hi
    rw [List.getElem?_append_left (by simp; omega)]
    simp [hi]
  have htail_get : ∀ j, bs[m + j]? = tail[j]? := by
    intro j
    rw [List.getElem?_append_right (by simp)]
    simp
  have htail0 : tail[0]? ≠ some true := by
    rcases htail with rfl | ⟨t', rfl⟩ <;> simp
  unfold popRunCount
  set S := (Finset.range bs.length).filter (fun i ↦
    bs[i]? = some true ∧ ((0 < i ∧ bs[i - 1]? = some true) ∨ bs[i + 1]? = some true))
  set T := (Finset.range tail.length).filter (fun j ↦
    tail[j]? = some true ∧ ((0 < j ∧ tail[j - 1]? = some true) ∨ tail[j + 1]? = some true))
  set L := if 2 ≤ m then Finset.range m else ∅
  have hdisj : Disjoint L (T.image (fun j ↦ m + j)) := by
    rw [Finset.disjoint_left]
    intro i hiL hiT
    rcases Finset.mem_image.mp hiT with ⟨j, _, rfl⟩
    by_cases hm : 2 ≤ m
    · simp only [L, hm, ↓reduceIte, Finset.mem_range] at hiL
      omega
    · simp [L, hm] at hiL
  have hEq : S = L ∪ T.image (fun j ↦ m + j) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hi
      rcases Finset.mem_filter.mp hi with ⟨hir, htrue, hadj⟩
      rw [Finset.mem_range, List.length_append, List.length_replicate] at hir
      by_cases him : i < m
      · left
        have hm2 : 2 ≤ m := by
          rcases hadj with ⟨hipos, _⟩ | hnext
          · omega
          · by_contra hlt
            have hm1 : m = 1 := by omega
            have hi0 : i = 0 := by omega
            subst hi0
            have h1 : bs[1]? = tail[0]? := by
              simpa [hm1] using htail_get 0
            rw [h1] at hnext
            exact htail0 hnext
        simp [L, hm2, him]
      · right
        refine ⟨i - m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩,
          by omega⟩
        · have heq : m + (i - m) = i := by omega
          rw [← htail_get (i - m), heq]
          exact htrue
        · have him_pos : 0 < i - m := by
            by_contra h0
            have hieq : i = m := by omega
            have h1 : bs[m]? = tail[0]? := by simpa using htail_get 0
            rw [hieq, h1] at htrue
            exact htail0 htrue
          rcases hadj with ⟨_, hprev⟩ | hnext
          · left
            refine ⟨him_pos, ?_⟩
            have heq : m + (i - m - 1) = i - 1 := by omega
            rw [← htail_get (i - m - 1), heq]
            exact hprev
          · right
            have heq : m + (i - m + 1) = i + 1 := by omega
            rw [← htail_get (i - m + 1), heq]
            exact hnext
    · intro hi
      rcases hi with hiL | ⟨j, hjT, rfl⟩
      · by_cases hm2 : 2 ≤ m
        · simp only [L, hm2, ↓reduceIte, Finset.mem_range] at hiL
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp [bs]; omega),
            hhead i hiL, ?_⟩
          by_cases hi0 : i = 0
          · subst hi0
            right
            exact hhead 1 (by omega)
          · left
            exact ⟨by omega, hhead (i - 1) (by omega)⟩
        · simp [L, hm2] at hiL
      · rcases Finset.mem_filter.mp hjT with ⟨hjr, htrue, hadj⟩
        rw [Finset.mem_range] at hjr
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp [bs]; omega), ?_, ?_⟩
        · rw [htail_get]
          exact htrue
        · rcases hadj with ⟨hjpos, hprev⟩ | hnext
          · left
            refine ⟨by omega, ?_⟩
            have heq : m + j - 1 = m + (j - 1) := by omega
            rw [heq, htail_get]
            exact hprev
          · right
            have heq : m + j + 1 = m + (j + 1) := by omega
            rw [heq, htail_get]
            exact hnext
  rw [hEq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
  by_cases hm2 : 2 ≤ m
  · simp [L, hm2]
  · simp [L, hm2]

private theorem list_split_leading_true (bs : List Bool) :
    ∃ (m : ℕ) (tail : List Bool),
      bs = List.replicate m true ++ tail ∧
      (tail = [] ∨ ∃ t', tail = false :: t') := by
  induction bs with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons b rest ih =>
    cases b with
    | false => exact ⟨0, false :: rest, rfl, Or.inr ⟨rest, rfl⟩⟩
    | true =>
      rcases ih with ⟨m, tail, hrest, htail⟩
      exact ⟨m + 1, tail, by simp [List.replicate_succ, hrest], htail⟩

/-- Core inequality on push/pop sequences (`main.tex` lines 433–441):
`3 * (outLen + q_out) + N ≤ 3 * (|bs| + q_in)`. -/
theorem outputFromPops_bound (q : Fin 2) (bs : List Bool) :
    3 * ((outputFromPops q bs).2 + (outputFromPops q bs).1.val) + popRunCount bs ≤
      3 * (bs.length + q.val) := by
  suffices h : ∀ n (bs : List Bool) (q : Fin 2), bs.length ≤ n →
      3 * ((outputFromPops q bs).2 + (outputFromPops q bs).1.val) + popRunCount bs ≤
        3 * (bs.length + q.val) from h bs.length bs q le_rfl
  intro n
  induction n with
  | zero =>
    intro bs q hlen
    rcases List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen) with rfl
    simp [outputFromPops]
  | succ n ih =>
    intro bs q hlen
    cases bs with
    | nil => simp [outputFromPops]
    | cons b rest =>
      cases b with
      | false =>
        rw [popRunCount_cons_false]
        have hih := ih rest 0 (by simp at hlen; omega)
        simp only [outputFromPops, List.length_cons, Fin.val_zero, Nat.add_zero] at hih ⊢
        fin_cases q <;> simp at hih ⊢ <;> omega
      | true =>
        rcases list_split_leading_true (true :: rest) with ⟨m, tail, heq, htail⟩
        have hm_pos : 1 ≤ m := by
          cases m with
          | zero =>
            simp only [List.replicate_zero, List.nil_append] at heq
            rcases htail with rfl | ⟨t', rfl⟩ <;> cases heq
          | succ m' => omega
        have hlen_tail : tail.length ≤ n := by
          have := congrArg List.length heq
          simp only [List.length_cons, List.length_append, List.length_replicate] at this hlen
          omega
        rw [heq, outputFromPops_append, popRunCount_replicate_true_append m tail htail]
        dsimp only
        set r₁ := outputFromPops q (List.replicate m true)
        have hr₁ : r₁.2 + r₁.1.val + (m + q.val) / 2 = m + q.val :=
          outputFromPops_replicate_true q m
        have hih := ih tail r₁.1 hlen_tail
        have hblk : (if 2 ≤ m then m else 0) ≤ 3 * ((m + q.val) / 2) := by
          split_ifs with hm2
          · omega
          · omega
        simp only [List.length_append, List.length_replicate]
        omega

/-! ## Step 2: Annotated Stack Trace, Matching Edges, and Long Edges -/

/-- Annotated stack trace of `𝒯_k` starting at position `i` with annotated stack `st` (storing
`(symbol, pushPosition)`), returning `(finalStack, matchedEdges, popFlags)`. -/
def traceEdges {k : ℕ} (i : ℕ) (st : List (Fin k × ℕ)) :
    List (Fin k) → List (Fin k × ℕ) × List (ℕ × ℕ) × List Bool
  | [] => (st, [], [])
  | a :: as =>
    match st.reverse with
    | (b, p) :: rest =>
      if b = a then
        let r := traceEdges (i + 1) rest.reverse as
        (r.1, (p, i) :: r.2.1, true :: r.2.2)
      else
        let r := traceEdges (i + 1) (st ++ [(a, i)]) as
        (r.1, r.2.1, false :: r.2.2)
    | [] =>
      let r := traceEdges (i + 1) (st ++ [(a, i)]) as
      (r.1, r.2.1, false :: r.2.2)

private theorem traceEdges_stack {k : ℕ} (i : ℕ) (st : List (Fin k × ℕ)) (w : List (Fin k)) :
    (traceEdges i st w).1.map Prod.fst = w.foldl pushReduce (st.map Prod.fst) := by
  induction w generalizing i st with
  | nil => rfl
  | cons a as ih =>
    rcases st.eq_nil_or_concat with rfl | ⟨t, ⟨b, p⟩, rfl⟩
    · simp only [traceEdges, List.reverse_nil, List.nil_append, List.map_nil, List.foldl_cons,
        pushReduce_nil]
      simpa using ih (i + 1) [(a, i)]
    · rw [List.concat_eq_append]
      simp only [traceEdges, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.reverse_reverse, List.map_append, List.map_cons,
        List.map_nil, List.foldl_cons, pushReduce_append_singleton]
      split_ifs with hba
      · exact ih (i + 1) t
      · simpa [List.append_assoc] using ih (i + 1) (t ++ [(b, p), (a, i)])

private theorem traceEdges_output {k : ℕ} (i : ℕ) (q : Fin 2) (st : List (Fin k × ℕ))
    (w : List (Fin k)) :
    ((tkRun q (st.map Prod.fst) w).1, (tkRun q (st.map Prod.fst) w).2.2.length) =
      outputFromPops q (traceEdges i st w).2.2 := by
  induction w generalizing i q st with
  | nil => simp [tkRun_nil, traceEdges]
  | cons a as ih =>
    rcases st.eq_nil_or_concat with rfl | ⟨t, ⟨b, p⟩, rfl⟩
    · simp only [traceEdges, List.reverse_nil, List.nil_append, List.map_nil, tkRun_cons,
        tkStep_nil, outputFromPops]
      have hih := ih (i + 1) 0 [(a, i)]
      simp only [List.map_cons, List.map_nil] at hih
      fin_cases q <;> simp [← hih] <;> omega
    · rw [List.concat_eq_append]
      simp only [traceEdges, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.reverse_reverse, List.map_append, List.map_cons,
        List.map_nil, tkRun_cons, tkStep_append_singleton]
      by_cases hba : b = a
      · simp only [hba, ↓reduceIte, outputFromPops]
        rcases (show q = 0 ∨ q = 1 by fin_cases q <;> simp) with rfl | rfl
        · simp only [↓reduceIte, List.length_append, List.length_nil, Nat.zero_add]
          exact ih (i + 1) 1 t
        · simp only [Fin.reduceEq, ↓reduceIte, List.length_append, List.length_singleton]
          have hih := ih (i + 1) 0 t
          rw [← hih]
      · simp only [hba, ↓reduceIte, outputFromPops]
        have hih := ih (i + 1) 0 (t ++ [(b, p), (a, i)])
        simp only [List.map_append, List.map_cons, List.map_nil] at hih
        fin_cases q <;> simp [List.append_assoc, ← hih] <;> omega

private theorem traceEdges_pops_length {k : ℕ} (i : ℕ) (st : List (Fin k × ℕ)) (w : List (Fin k)) :
    (traceEdges i st w).2.2.length = w.length := by
  induction w generalizing i st with
  | nil => rfl
  | cons a as ih =>
    rcases st.eq_nil_or_concat with rfl | ⟨t, ⟨b, p⟩, rfl⟩
    · simp [traceEdges, ih]
    · rw [List.concat_eq_append]
      simp only [traceEdges, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.reverse_reverse]
      split_ifs <;> simp [ih]

private theorem traceEdges_covers {k : ℕ} (i : ℕ) (st : List (Fin k × ℕ)) (w : List (Fin k)) :
    ∀ j : ℕ, (j ∈ st.map Prod.snd ∨ (i ≤ j ∧ j < i + w.length)) →
      j ∈ (traceEdges i st w).1.map Prod.snd ∨
        ∃ e ∈ (traceEdges i st w).2.1, j = e.1 ∨ j = e.2 := by
  induction w generalizing i st with
  | nil =>
    intro j hj
    rcases hj with hj | ⟨h1, h2⟩
    · exact Or.inl hj
    · simp at h2; omega
  | cons a as ih =>
    intro j hj
    rcases st.eq_nil_or_concat with rfl | ⟨t, ⟨b, p⟩, rfl⟩
    · simp only [traceEdges, List.reverse_nil, List.nil_append]
      apply ih (i + 1) [(a, i)] j
      rcases hj with hj | ⟨h1, h2⟩
      · simp at hj
      · by_cases hji : j = i
        · left; simp [hji]
        · right; simp at h2; omega
    · rw [List.concat_eq_append] at hj ⊢
      simp only [traceEdges, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.reverse_reverse]
      split_ifs with hba
      · by_cases hjp : j = p
        · right; exact ⟨(p, i), List.mem_cons_self, Or.inl hjp⟩
        · by_cases hji : j = i
          · right; exact ⟨(p, i), List.mem_cons_self, Or.inr hji⟩
          · have hrec : j ∈ t.map Prod.snd ∨ (i + 1 ≤ j ∧ j < i + 1 + as.length) := by
              rcases hj with hj | ⟨h1, h2⟩
              · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
                  List.mem_singleton] at hj
                rcases hj with hj | hj
                · exact Or.inl hj
                · exact False.elim (hjp hj)
              · right; simp at h2; omega
            rcases ih (i + 1) t j hrec with h1 | ⟨e, he, hje⟩
            · exact Or.inl h1
            · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hje⟩
      · apply ih (i + 1) (t ++ [(b, p)] ++ [(a, i)]) j
        rcases hj with hj | ⟨h1, h2⟩
        · left
          simp only [List.map_append, List.mem_append] at hj ⊢
          exact Or.inl hj
        · by_cases hji : j = i
          · left; simp [hji]
          · right; simp at h2; omega

private theorem traceEdges_snd_ge_and_nodup {k : ℕ} (i : ℕ) (st : List (Fin k × ℕ))
    (w : List (Fin k)) :
    (∀ e ∈ (traceEdges i st w).2.1, i ≤ e.2) ∧
      ((traceEdges i st w).2.1.map Prod.snd).Nodup := by
  induction w generalizing i st with
  | nil => simp [traceEdges]
  | cons a as ih =>
    rcases st.eq_nil_or_concat with rfl | ⟨t, ⟨b, p⟩, rfl⟩
    · simp only [traceEdges, List.reverse_nil, List.nil_append]
      rcases ih (i + 1) [(a, i)] with ⟨hge, hnd⟩
      exact ⟨fun e he ↦ Nat.le_of_succ_le (hge e he), hnd⟩
    · rw [List.concat_eq_append]
      simp only [traceEdges, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.reverse_reverse]
      split_ifs with hba
      · rcases ih (i + 1) t with ⟨hge, hnd⟩
        refine ⟨?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact le_rfl
          · exact Nat.le_of_succ_le (hge e he')
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hnd⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨e, he, hsnd⟩
          have := hge e he
          omega
      · rcases ih (i + 1) (t ++ [(b, p)] ++ [(a, i)]) with ⟨hge, hnd⟩
        exact ⟨fun e he ↦ Nat.le_of_succ_le (hge e he), hnd⟩

private theorem traceEdges_edges_spec {k : ℕ} (v : List (Fin k))
    (i : ℕ) (st : List (Fin k × ℕ)) (w : List (Fin k)) (prevPop : Bool)
    (hst_lt : ∀ x ∈ st, x.2 < i)
    (hst_val : ∀ x ∈ st, v[x.2]? = some x.1)
    (hw : ∀ j (hj : j < w.length), v[i + j]? = some (w[j]'hj))
    (hprev : prevPop = false → ∀ b p, st.getLast? = some (b, p) → i = p + 1) :
    ∀ e ∈ (traceEdges i st w).2.1,
      e.1 < e.2 ∧ i ≤ e.2 ∧ e.2 < i + w.length ∧
      v[e.1]? = v[e.2]? ∧
      (traceEdges i st w).2.2[e.2 - i]? = some true ∧
      (e.1 + 1 < e.2 →
        (e.2 = i ∧ prevPop = true) ∨
        (i < e.2 ∧ (traceEdges i st w).2.2[e.2 - i - 1]? = some true)) := by
  induction w generalizing i st prevPop with
  | nil =>
    intro e he
    simp [traceEdges] at he
  | cons a as ih =>
    have hva : v[i]? = some a := by simpa using hw 0 (Nat.succ_pos _)
    have hwas : ∀ j (hj : j < as.length), v[i + 1 + j]? = some (as[j]'hj) := by
      intro j hj
      have := hw (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    rcases st.eq_nil_or_concat with rfl | ⟨t, ⟨b, p⟩, rfl⟩
    · simp only [traceEdges, List.reverse_nil, List.nil_append]
      have hih := ih (i + 1) [(a, i)] false
        (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; omega)
        (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hva)
        hwas
        (by
          intro _ b' p' hlast
          simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
          rcases hlast with ⟨_, rfl⟩
          rfl)
      intro e he
      rcases hih e he with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, by omega, by simp; omega, h4, ?_, ?_⟩
      · have hsub : e.2 - i = (e.2 - (i + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ]
        exact h5
      · intro hlong
        rcases h6 hlong with ⟨_, hfalse⟩ | ⟨hgt, hp⟩
        · cases hfalse
        · right
          refine ⟨by omega, ?_⟩
          have hsub : e.2 - i - 1 = (e.2 - (i + 1) - 1) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]
          exact hp
    · rw [List.concat_eq_append] at hst_lt hst_val hprev ⊢
      simp only [traceEdges, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.reverse_reverse]
      have hp_lt : p < i := hst_lt (b, p) (by simp)
      have hp_val : v[p]? = some b := hst_val (b, p) (by simp)
      split_ifs with hba
      · subst hba
        have hih := ih (i + 1) t true
          (fun x hx ↦ Nat.lt_succ_of_lt (hst_lt x (by simp [hx])))
          (fun x hx ↦ hst_val x (by simp [hx]))
          hwas
          (fun h ↦ by cases h)
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · refine ⟨hp_lt, le_rfl, by simp, hp_val.trans hva.symm, by simp, ?_⟩
          intro hlong
          left
          refine ⟨rfl, ?_⟩
          cases hpp : prevPop with
          | true => rfl
          | false =>
            have hlast : (t ++ [(b, p)]).getLast? = some (b, p) := by simp
            have := hprev hpp b p hlast
            omega
        · rcases hih e he' with ⟨h1, h2, h3, h4, h5, h6⟩
          refine ⟨h1, by omega, by simp; omega, h4, ?_, ?_⟩
          · have hsub : e.2 - i = (e.2 - (i + 1)) + 1 := by omega
            rw [hsub, List.getElem?_cons_succ]
            exact h5
          · intro hlong
            right
            refine ⟨by omega, ?_⟩
            by_cases heq : e.2 = i + 1
            · rw [heq]
              simp
            · rcases h6 hlong with ⟨heq', _⟩ | ⟨hgt, hp⟩
              · exact False.elim (heq heq')
              · have hsub : e.2 - i - 1 = (e.2 - (i + 1) - 1) + 1 := by omega
                rw [hsub, List.getElem?_cons_succ]
                exact hp
      · have hih := ih (i + 1) (t ++ [(b, p)] ++ [(a, i)]) false
          (by
            intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with (hx | rfl) | rfl
            · exact Nat.lt_succ_of_lt (hst_lt x (by simp [hx]))
            · exact Nat.lt_succ_of_lt hp_lt
            · exact Nat.lt_succ_self i)
          (by
            intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with (hx | rfl) | rfl
            · exact hst_val x (by simp [hx])
            · exact hp_val
            · exact hva)
          hwas
          (by
            intro _ b' p' hlast
            simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
            rcases hlast with ⟨_, rfl⟩
            rfl)
        intro e he
        rcases hih e he with ⟨h1, h2, h3, h4, h5, h6⟩
        refine ⟨h1, by omega, by simp; omega, h4, ?_, ?_⟩
        · have hsub : e.2 - i = (e.2 - (i + 1)) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]
          exact h5
        · intro hlong
          rcases h6 hlong with ⟨_, hfalse⟩ | ⟨hgt, hp⟩
          · cases hfalse
          · right
            refine ⟨by omega, ?_⟩
            have hsub : e.2 - i - 1 = (e.2 - (i + 1) - 1) + 1 := by omega
            rw [hsub, List.getElem?_cons_succ]
            exact hp

/-! ## Step 3: Combining Long Edges, Unit Blocks, and Output Length -/

/-- General output-length bound for any balanced word `v` (`reduceWord v = []`) and any starting
state `q : Fin 2`, using the potential `Φ(q) = q.val ∈ {0, 1}`:
`6 * (outLen + q_out) + unitBlockCount v ≤ 6 * (|v| + q_in)`. -/
theorem tkRun_output_bound_of_reduceWord_nil {k : ℕ} (q : Fin 2) {v : List (Fin k)}
    (hbal : reduceWord v = []) :
    6 * ((tkRun q [] v).2.2.length + (tkRun q [] v).1.val) + unitBlockCount v ≤
      6 * (v.length + q.val) := by
  set res := traceEdges 0 [] v
  set edges := res.2.1
  set pops := res.2.2
  have hst_empty : res.1 = [] := by
    have hmap : res.1.map Prod.fst = [] := by
      rw [traceEdges_stack, List.map_nil, ← reduceWord_eq_foldl]
      exact hbal
    exact List.map_eq_nil_iff.mp hmap
  have hpops_len : pops.length = v.length := traceEdges_pops_length 0 [] v
  have hout := traceEdges_output 0 q [] v
  have hspec := traceEdges_edges_spec v 0 [] v false
    (by simp) (by simp)
    (fun j hj ↦ by simp [List.getElem?_eq_getElem hj])
    (by simp)
  have hnd : (edges.map Prod.snd).Nodup := (traceEdges_snd_ge_and_nodup 0 [] v).2
  set longEdges := edges.filter (fun e ↦ decide (e.1 + 1 < e.2))
  -- 1. Every unit block is an endpoint of a long edge (`unitBlockCount v ≤ 2 * longEdges.length`).
  have hunit_le : unitBlockCount v ≤ 2 * longEdges.length := by
    rw [unitBlockCount_eq_card_filter]
    set U := (Finset.univ : Finset (Fin v.length)).filter (fun i ↦ IsUnitBlock v i)
    set Epts : Finset ℕ := (longEdges.flatMap (fun e ↦ [e.1, e.2])).toFinset
    have hU_sub : U.image Fin.val ⊆ Epts := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨idx, hidx, rfl⟩
      have hunit := (isUnitBlock_iff v idx).mp (Finset.mem_filter.mp hidx).2
      have hcov := traceEdges_covers 0 [] v idx.val
        (Or.inr ⟨Nat.zero_le _, by simp⟩)
      rw [hst_empty] at hcov
      rcases hcov with hmem | ⟨e, he, hje⟩
      · simp at hmem
      · rcases hspec e he with ⟨hlt, _, hltv, hveq, _, _⟩
        have hlong : e.1 + 1 < e.2 := by
          by_contra hnot
          have heq : e.2 = e.1 + 1 := by omega
          rcases hje with h1 | h2
          · have hneq := hunit.2 (by omega)
            rw [h1, ← heq] at hneq
            exact hneq hveq
          · have hneq := hunit.1 (by omega)
            have hsub : idx.val - 1 = e.1 := by omega
            rw [hsub, h2] at hneq
            exact hneq hveq
        have he_long : e ∈ longEdges := List.mem_filter.mpr ⟨he, decide_eq_true hlong⟩
        rw [List.mem_toFinset, List.mem_flatMap]
        exact ⟨e, he_long, by simpa using hje⟩
    have hcard_Epts : Epts.card ≤ 2 * longEdges.length := by
      calc
        Epts.card ≤ (longEdges.flatMap (fun e ↦ [e.1, e.2])).length := List.toFinset_card_le _
        _ = 2 * longEdges.length := by
          rw [List.length_flatMap]
          have hmap : longEdges.map (fun e ↦ ([e.1, e.2] : List ℕ).length) =
              List.replicate longEdges.length 2 := by
            apply List.eq_replicate_iff.mpr
            refine ⟨by simp, ?_⟩
            intro x hx
            rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
            rfl
          rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
    calc
      U.card = (U.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ Epts.card := Finset.card_le_card hU_sub
      _ ≤ 2 * longEdges.length := hcard_Epts
  -- 2. Every long edge's arrival `e.2` lies in `popRunCount pops`, and arrivals are distinct.
  have hlong_le : longEdges.length ≤ popRunCount pops := by
    unfold popRunCount
    set P := (Finset.range pops.length).filter (fun i ↦
      pops[i]? = some true ∧ ((0 < i ∧ pops[i - 1]? = some true) ∨ pops[i + 1]? = some true))
    have hsub : (longEdges.map Prod.snd).toFinset ⊆ P := by
      intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx
      rcases hx with ⟨e, he, rfl⟩
      rcases List.mem_filter.mp he with ⟨he', hlong⟩
      have hlong' : e.1 + 1 < e.2 := of_decide_eq_true hlong
      rcases hspec e he' with ⟨_, _, hltv, _, hpop, hprev⟩
      rcases hprev hlong' with ⟨_, hfalse⟩ | ⟨hgt, hprevpop⟩
      · cases hfalse
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, Or.inl ⟨hgt, ?_⟩⟩
        · simpa using hpop
        · simpa using hprevpop
    have hnd_long : (longEdges.map Prod.snd).Nodup :=
      hnd.sublist ((List.filter_sublist).map Prod.snd)
    calc
      longEdges.length = (longEdges.map Prod.snd).length := (List.length_map _).symm
      _ = (longEdges.map Prod.snd).toFinset.card := (List.toFinset_card_of_nodup hnd_long).symm
      _ ≤ P.card := Finset.card_le_card hsub
  -- 3. Combine with the pop-run accounting bound.
  have hpop_bound := outputFromPops_bound q pops
  have hq_eq : (tkRun q [] v).1 = (outputFromPops q pops).1 := congrArg Prod.fst hout
  have hlen_eq : (tkRun q [] v).2.2.length = (outputFromPops q pops).2 := congrArg Prod.snd hout
  rw [hq_eq, hlen_eq]
  rw [hpops_len] at hpop_bound
  omega

/-- Lemma `lem:output` (`main.tex` lines 424–428), standalone run starting from the initial
configuration `⟨0, [⊥]⟩`: while reading `w_n w̃_n`, the transducer `𝒯_k` writes at most
`|w_n w̃_n| - h / 6` symbols where `h` is the number of blocks of length `1` in `w_n w̃_n`. -/
theorem transducer_output_blockWord_le {k n : ℕ} {out : List (OutSym k)}
    {C : Config (StackSym k) (Fin 2)}
    (hrun : (transducer k).FiniteRun (transducer k).initConfig (blockWord k n) out C) :
    (out.length : ℝ) ≤
      ((blockWord k n).length : ℝ) - (unitBlockCount (blockWord k n) : ℝ) / 6 := by
  have hsim := finiteRun_tkRun (k := k) 0 [] (blockWord k n)
  rw [show (⟨0, stackOfList ([] : List (Fin k))⟩ : Config (StackSym k) (Fin 2)) =
      (transducer k).initConfig by rw [stackOfList_nil, transducer_initConfig]] at hsim
  have hout : out = (tkRun 0 [] (blockWord k n)).2.2 :=
    (hrun.deterministic (transducer_isDeterministic k) hsim).1
  rw [hout]
  have hnat := tkRun_output_bound_of_reduceWord_nil (k := k) 0 (v := blockWord k n)
    (by rw [blockWord_eq_append_reverse]; exact reduceWord_append_reverse (lexWord k n))
  simp only [Fin.val_zero, Nat.add_zero] at hnat
  have hnat' : 6 * (tkRun 0 [] (blockWord k n)).2.2.length + unitBlockCount (blockWord k n) ≤
      6 * (blockWord k n).length := by omega
  have hreal : (6 : ℝ) * ((tkRun 0 [] (blockWord k n)).2.2.length : ℝ) +
      (unitBlockCount (blockWord k n) : ℝ) ≤ 6 * ((blockWord k n).length : ℝ) := by
    exact_mod_cast hnat'
  linarith

/-- Lemma `lem:output` (`main.tex` lines 424–428) inside the infinite run of `𝒯_k` on
`x = w₁ w̃₁ w₂ w̃₂ ⋯`: while reading the `m`-th palindrome block `w_{m+1} w̃_{m+1}`, the number of
symbols written is at most `|w_{m+1} w̃_{m+1}| - h / 6`. -/
theorem transducerInfiniteRun_output_blockWord_le {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ((((List.range (blockWord k (m + 1)).length).map (cumBlockLen k m + ·)).flatMap
        (transducerInfiniteRun (targetSeq k hk)).outputs).length : ℝ) ≤
      ((blockWord k (m + 1)).length : ℝ) - (unitBlockCount (blockWord k (m + 1)) : ℝ) / 6 := by
  set r := transducerInfiniteRun (targetSeq k hk)
  have hseg := r.finiteRun_segment (cumBlockLen k m) (blockWord k (m + 1)).length
  rw [segment_targetSeq_eq_blockWord hk m, ← cumBlockLen_succ] at hseg
  set C₁ := r.configs (cumBlockLen k m)
  set C₂ := r.configs (cumBlockLen k (m + 1))
  have hstk₁ : C₁.stack = stackOfList [] := by
    rw [stackOfList_nil]
    exact transducer_stack_after_cumBlockLen hk m
  have hC₁ : C₁ = ⟨C₁.state, stackOfList []⟩ := Config.ext rfl hstk₁
  rw [hC₁] at hseg
  have hsim := finiteRun_tkRun C₁.state [] (blockWord k (m + 1))
  obtain ⟨hout, hC₂⟩ := hseg.deterministic (transducer_isDeterministic k) hsim
  rw [hout]
  have hnat := tkRun_output_bound_of_reduceWord_nil (k := k) C₁.state (v := blockWord k (m + 1))
    (by rw [blockWord_eq_append_reverse]; exact reduceWord_append_reverse (lexWord k (m + 1)))
  have hst_le : C₁.state.val ≤ (tkRun C₁.state [] (blockWord k (m + 1))).1.val := by
    have h1 := transducerInfiniteRun_state_le_next hk m
    have hst₂ : C₂.state = (tkRun C₁.state [] (blockWord k (m + 1))).1 := by
      rw [hC₂]
    rwa [← hst₂]
  have hnat' : 6 * (tkRun C₁.state [] (blockWord k (m + 1))).2.2.length +
      unitBlockCount (blockWord k (m + 1)) ≤ 6 * (blockWord k (m + 1)).length := by omega
  have hreal : (6 : ℝ) * ((tkRun C₁.state [] (blockWord k (m + 1))).2.2.length : ℝ) +
      (unitBlockCount (blockWord k (m + 1)) : ℝ) ≤
        6 * ((blockWord k (m + 1)).length : ℝ) := by
    exact_mod_cast hnat'
  linarith

end Papers.arxiv_2205_00734
