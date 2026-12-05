module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cenzato, Veronica Guerrini,
   Zsuzsanna Lipták, Giovanna Rosone, "Computing the optimal BWT of very large string
   collections", arXiv:2212.01156, https://arxiv.org/abs/2212.01156. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01156.Defs
public import Papers.arxiv_2212_01156.Permutations
public import Mathlib.Data.Finset.Sort

/-!
# Optimal BWT Algorithm (`Algorithm 1`), Exact Optimality, and Reduced-SAP Equivalence

This module formalizes Section 3.1 and Algorithm 1 (`algo:opt`) of Cenzato, Guerrini, Lipták,
and Rosone (*"Computing the optimal BWT of very large string collections"*, `arXiv:2212.01156`,
`main.tex:348-441`):

- The exact border-match dynamic program `(optMatches, optEndSet)` on sequences of interval
  supports and its universal lower bound (`dp_numRuns_lower_bound`) on `numRuns` for any
  block-wise permutation preserving Parikh vectors (`Section 3.1`, `main.tex:391-395`).
- The computable single-pass stack algorithm `algoOpt` (`OptBWTState`, `processParikh`,
  `flushStackBWT`, `finishOptBWT`) implementing Algorithm 1 (`algo:opt`, `main.tex:398-441`).
- Exact optimality (`algoOpt_numRuns_add_optMatches`, `algoOpt_le_numRuns`) and tuple-expansion
  correctness (`algoOpt_isValidTupleExpansion`) of Algorithm 1.
- End-to-end paper headline theorems for any string collection `M : Fin k → List α`:
  - `optBWT_realizable`: there exists a permutation `π : Equiv.Perm (Fin k)` such that
    `mdolBWT (M ∘ π) = optBWT M` (`Abstract`, `Section 1`, `main.tex:197, 243-244`).
  - `optBWT_optimal`: for every permutation `π : Equiv.Perm (Fin k)`,
    `numRuns (optBWT M) ≤ numRuns (mdolBWT (M ∘ π))` (`main.tex:195-200, 243-244`).
  - `optBWT_of_reducedSap_eq_optBWT`: computing `optBWT` from the reduced SAP-array produces
    the exact same string as computing `optBWT` from the full SAP-array (`Section 3`,
    `main.tex:348-351`).
-/

public section

namespace Papers.arxiv_2212_01156

section BorderMatchDP

/-- Sum of support sizes across a list of interval supports. -/
@[expose] def sumSupportCard {β : Type*} (Ts : List (Finset β)) : ℕ :=
  (Ts.map Finset.card).sum

@[simp]
theorem sumSupportCard_nil {β : Type*} : sumSupportCard ([] : List (Finset β)) = 0 :=
  rfl

theorem sumSupportCard_append {β : Type*} (Ts₁ Ts₂ : List (Finset β)) :
    sumSupportCard (Ts₁ ++ Ts₂) = sumSupportCard Ts₁ + sumSupportCard Ts₂ := by
  simp [sumSupportCard]

@[simp]
theorem sumSupportCard_singleton {β : Type*} (T : Finset β) : sumSupportCard [T] = T.card := by
  simp [sumSupportCard]

variable {β : Type*} [DecidableEq β]

/-- One step of the exact left-to-right border-match dynamic program on interval supports,
tracking `(maxMatches, optimalEndingChars)` (`Section 3.1`, `main.tex:391-395`). -/
@[expose] def dpStep (state : ℕ × Finset β) (T : Finset β) : ℕ × Finset β :=
  let (m, S) := state
  let I := S ∩ T
  if T.card ≤ 1 then
    if I.Nonempty then (m + 1, T) else (m, T)
  else if I.card = 0 then
    (m, T)
  else if I.card = 1 then
    (m + 1, T \ I)
  else
    (m + 1, T)

/-- Exact border-match dynamic program over a list of interval supports. -/
@[expose] def optDP (Ts : List (Finset β)) : ℕ × Finset β :=
  Ts.foldl dpStep (0, ∅)

/-- Maximum number of border merges achievable across a sequence of interval supports. -/
@[expose] def optMatches (Ts : List (Finset β)) : ℕ :=
  (optDP Ts).1

/-- Set of ending characters achieving `optMatches Ts`. -/
@[expose] def optEndSet (Ts : List (Finset β)) : Finset β :=
  (optDP Ts).2

@[simp]
theorem optDP_nil : optDP ([] : List (Finset β)) = (0, ∅) :=
  rfl

theorem optDP_append_singleton (Ts : List (Finset β)) (T : Finset β) :
    optDP (Ts ++ [T]) = dpStep (optDP Ts) T := by
  simp [optDP]

private theorem optDP_singleton (T : Finset β) : optDP [T] = (0, T) := by
  simp only [optDP, List.foldl_cons, List.foldl_nil, dpStep, Finset.empty_inter,
    Finset.not_nonempty_empty, ↓reduceIte, Finset.card_empty]
  split_ifs <;> rfl

private theorem dp_lower_bound_aux (Us : List (List β)) (hUs : ∀ u ∈ Us, u ≠ []) :
    let Ts := Us.map List.toFinset
    sumSupportCard Ts ≤ numRuns Us.flatten + optMatches Ts ∧
    (∀ hne : Us.flatten ≠ [], Us.flatten.getLast hne ∉ optEndSet Ts →
      sumSupportCard Ts + 1 ≤ numRuns Us.flatten + optMatches Ts) := by
  induction Us using List.reverseRecOn with
  | nil =>
    simp [optMatches, sumSupportCard]
  | append_singleton Us u ih =>
    have hUs' : ∀ v ∈ Us, v ≠ [] := fun v hv ↦ hUs v (List.mem_append_left [u] hv)
    have hu : u ≠ [] := hUs u (List.mem_append_right Us List.mem_cons_self)
    rcases ih hUs' with ⟨ih1, ih2⟩
    have hcard_u : u.toFinset.card ≤ numRuns u := card_toFinset_le_numRuns u
    by_cases hflat_nil : Us.flatten = []
    · have hUs_nil : Us = [] := by
        cases Us with
        | nil => rfl
        | cons v vs =>
          have hv : v ≠ [] := hUs' v List.mem_cons_self
          simp only [List.flatten_cons, List.append_eq_nil_iff] at hflat_nil
          exact absurd hflat_nil.1 hv
      subst hUs_nil
      simp only [List.nil_append, List.map_cons, List.map_nil, sumSupportCard_singleton,
        List.flatten_cons, List.flatten_nil, List.append_nil, optMatches, optEndSet,
        optDP_singleton]
      refine ⟨by omega, fun hne hnot ↦ ?_⟩
      exact absurd (List.mem_toFinset.mpr (List.getLast_mem hne)) hnot
    · have hconcat := numRuns_append_add_match hflat_nil hu
      have hf_mem : u.head hu ∈ u.toFinset := List.mem_toFinset.mpr (List.head_mem hu)
      have hc₂_mem : u.getLast hu ∈ u.toFinset := List.mem_toFinset.mpr (List.getLast_mem hu)
      simp only [List.map_append, List.map_singleton, sumSupportCard_append,
        sumSupportCard_singleton, List.flatten_append, List.flatten_singleton, optMatches,
        optEndSet, optDP_append_singleton]
      unfold optMatches at ih1 ih2
      unfold optEndSet at ih2
      unfold dpStep
      dsimp only
      by_cases hT1 : u.toFinset.card ≤ 1
      · simp only [hT1, ↓reduceIte]
        by_cases hI : ((optDP (Us.map List.toFinset)).2 ∩ u.toFinset).Nonempty
        · simp only [hI, ↓reduceIte]
          refine ⟨by split_ifs at hconcat <;> omega, fun hne hnot ↦ ?_⟩
          rw [List.getLast_append_of_ne_nil _ hu] at hnot
          exact absurd hc₂_mem hnot
        · simp only [hI, ↓reduceIte]
          refine ⟨?_, fun hne hnot ↦ ?_⟩
          · by_cases hmatch : Us.flatten.getLast hflat_nil = u.head hu
            · have hc₁_not : Us.flatten.getLast hflat_nil ∉ optEndSet (Us.map List.toFinset) := by
                intro hc₁_S
                exact hI ⟨u.head hu, Finset.mem_inter.mpr ⟨hmatch ▸ hc₁_S, hf_mem⟩⟩
              have h2 := ih2 hflat_nil hc₁_not
              simp only [hmatch, ↓reduceIte] at hconcat
              omega
            · simp only [hmatch, ↓reduceIte] at hconcat
              omega
          · rw [List.getLast_append_of_ne_nil _ hu] at hnot
            exact absurd hc₂_mem hnot
      · have hT2 : 2 ≤ u.toFinset.card := by omega
        simp only [hT1, ↓reduceIte]
        by_cases hI0 : ((optDP (Us.map List.toFinset)).2 ∩ u.toFinset).card = 0
        · simp only [hI0, ↓reduceIte]
          have hI_empty : (optDP (Us.map List.toFinset)).2 ∩ u.toFinset = ∅ :=
            Finset.card_eq_zero.mp hI0
          refine ⟨?_, fun hne hnot ↦ ?_⟩
          · by_cases hmatch : Us.flatten.getLast hflat_nil = u.head hu
            · have hc₁_not : Us.flatten.getLast hflat_nil ∉ optEndSet (Us.map List.toFinset) := by
                intro hc₁_S
                have hmem : u.head hu ∈ (optDP (Us.map List.toFinset)).2 ∩ u.toFinset :=
                  Finset.mem_inter.mpr ⟨hmatch ▸ hc₁_S, hf_mem⟩
                rw [hI_empty] at hmem
                exact Finset.notMem_empty _ hmem
              have h2 := ih2 hflat_nil hc₁_not
              simp only [hmatch, ↓reduceIte] at hconcat
              omega
            · simp only [hmatch, ↓reduceIte] at hconcat
              omega
          · rw [List.getLast_append_of_ne_nil _ hu] at hnot
            exact absurd hc₂_mem hnot
        · simp only [hI0, ↓reduceIte]
          by_cases hI1 : ((optDP (Us.map List.toFinset)).2 ∩ u.toFinset).card = 1
          · simp only [hI1, ↓reduceIte]
            rcases Finset.card_eq_one.mp hI1 with ⟨x, hx⟩
            refine ⟨by split_ifs at hconcat <;> omega, fun hne hnot ↦ ?_⟩
            rw [List.getLast_append_of_ne_nil _ hu] at hnot
            have hc₂_I : u.getLast hu ∈ (optDP (Us.map List.toFinset)).2 ∩ u.toFinset := by
              by_contra hnotI
              exact hnot (Finset.mem_sdiff.mpr ⟨hc₂_mem, hnotI⟩)
            have hc₂_eq_x : u.getLast hu = x := Finset.mem_singleton.mp (hx ▸ hc₂_I)
            by_cases hmatch : Us.flatten.getLast hflat_nil = u.head hu
            · by_cases hfx : u.head hu = x
              · have hfeq : u.head hu = u.getLast hu := hfx.trans hc₂_eq_x.symm
                have hstrict := card_toFinset_add_one_le_numRuns_of_head_eq_getLast hu hT2 hfeq
                simp only [hmatch, ↓reduceIte] at hconcat
                omega
              · have hc₁_not : Us.flatten.getLast hflat_nil ∉ optEndSet (Us.map List.toFinset) := by
                  intro hc₁_S
                  have hfI : u.head hu ∈ (optDP (Us.map List.toFinset)).2 ∩ u.toFinset :=
                    Finset.mem_inter.mpr ⟨hmatch ▸ hc₁_S, hf_mem⟩
                  exact hfx (Finset.mem_singleton.mp (hx ▸ hfI))
                have h2 := ih2 hflat_nil hc₁_not
                simp only [hmatch, ↓reduceIte] at hconcat
                omega
            · simp only [hmatch, ↓reduceIte] at hconcat
              omega
          · simp only [hI1, ↓reduceIte]
            refine ⟨by split_ifs at hconcat <;> omega, fun hne hnot ↦ ?_⟩
            rw [List.getLast_append_of_ne_nil _ hu] at hnot
            exact absurd hc₂_mem hnot

/-- Universal lower bound on the number of runs of any concatenation of nonempty blocks
having Parikh vectors `Ps` (`Section 3.1`, `main.tex:391-395`). -/
theorem dp_numRuns_lower_bound {Us : List (List β)} {Ps : List (β →₀ ℕ)}
    (hUs : ∀ u ∈ Us, u ≠ []) (hpar : Us.map parikhVec = Ps) :
    sumSupportCard (Ps.map Finsupp.support) ≤
      numRuns Us.flatten + optMatches (Ps.map Finsupp.support) := by
  have hmap : Ps.map Finsupp.support = Us.map List.toFinset := by
    rw [← hpar, List.map_map]
    rfl
  rw [hmap]
  exact (dp_lower_bound_aux Us hUs).1

end BorderMatchDP

section Algorithm1

/-- Computable zeroing of entry `x` in a Parikh vector `P : β →₀ ℕ` (`Algorithm 1` line 6,
`main.tex:424`). -/
@[expose] def parikhErase {β : Type*} [DecidableEq β] (P : β →₀ ℕ) (x : β) : β →₀ ℕ where
  support := P.support.erase x
  toFun c := if c = x then 0 else P c
  mem_support_toFun c := by
    simp only [Finset.mem_erase, ne_eq, Finsupp.mem_support_iff]
    by_cases h : c = x <;> simp [h]

@[simp]
theorem parikhErase_support {β : Type*} [DecidableEq β] (P : β →₀ ℕ) (x : β) :
    (parikhErase P x).support = P.support.erase x :=
  rfl

theorem parikhErase_apply_ne {β : Type*} [DecidableEq β] (P : β →₀ ℕ) {x c : β} (h : c ≠ x) :
    parikhErase P x c = P c := by
  simp [parikhErase, h]

private theorem expandParikh_cons_erase {β : Type*} [DecidableEq β] (P : β →₀ ℕ) {x : β}
    {ord : List β} (hx_not : x ∉ ord) :
    List.replicate (P x) x ++ expandParikh (parikhErase P x) ord = expandParikh P (x :: ord) := by
  rw [expandParikh_eq_flatMap, expandParikh_eq_flatMap, List.flatMap_cons]
  congr 1
  apply List.flatMap_congr
  intro c hc
  have hcx : c ≠ x := fun h ↦ hx_not (h ▸ hc)
  rw [parikhErase_apply_ne P hcx]

variable {β : Type*} [LinearOrder β]

/-- Order the elements of `S : Finset β` with `c` placed last. -/
@[expose] def orderSupportEnding (S : Finset β) (c : β) : List β :=
  (S.erase c).sort (· ≤ ·) ++ [c]

/-- Order the elements of `S : Finset β` with `first` placed first and `last` placed last. -/
@[expose] def orderSupportBetween (S : Finset β) (first last : β) : List β :=
  first :: (((S.erase first).erase last).sort (· ≤ ·) ++ [last])

private theorem orderSupportEnding_nodup (S : Finset β) (c : β) :
    (orderSupportEnding S c).Nodup := by
  unfold orderSupportEnding
  rw [List.nodup_append]
  refine ⟨(S.erase c).sort_nodup (· ≤ ·), List.nodup_singleton c, ?_⟩
  intro a ha b hb heq
  simp only [List.mem_singleton] at hb
  subst hb; subst heq
  have hmem := (Finset.mem_sort (r := (· ≤ ·))).mp ha
  exact (Finset.mem_erase.mp hmem).1 rfl

private theorem orderSupportEnding_toFinset (S : Finset β) {c : β} (hc : c ∈ S) :
    (orderSupportEnding S c).toFinset = S := by
  ext x
  simp only [orderSupportEnding, List.mem_toFinset, List.mem_append, Finset.mem_sort,
    Finset.mem_erase, List.mem_singleton]
  by_cases hxc : x = c
  · subst hxc; simp [hc]
  · simp [hxc]

private theorem orderSupportEnding_ne_nil (S : Finset β) (c : β) :
    orderSupportEnding S c ≠ [] := by
  simp [orderSupportEnding]

private theorem orderSupportEnding_getLast (S : Finset β) (c : β) :
    (orderSupportEnding S c).getLast (orderSupportEnding_ne_nil S c) = c := by
  simp [orderSupportEnding]

private theorem orderSupportBetween_nodup (S : Finset β) {first last : β} (hne : first ≠ last) :
    (orderSupportBetween S first last).Nodup := by
  unfold orderSupportBetween
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · have hm := (Finset.mem_sort (r := (· ≤ ·))).mp h1
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 rfl
    · exact hne (List.mem_singleton.mp h2)
  · rw [List.nodup_append]
    refine ⟨((S.erase first).erase last).sort_nodup (· ≤ ·), List.nodup_singleton last, ?_⟩
    intro a ha b hb heq
    simp only [List.mem_singleton] at hb
    subst hb; subst heq
    have hm := (Finset.mem_sort (r := (· ≤ ·))).mp ha
    exact (Finset.mem_erase.mp hm).1 rfl

private theorem orderSupportBetween_toFinset (S : Finset β) {first last : β}
    (hf : first ∈ S) (hl : last ∈ S) :
    (orderSupportBetween S first last).toFinset = S := by
  ext x
  simp only [orderSupportBetween, List.mem_toFinset, List.mem_cons, List.mem_append,
    Finset.mem_sort, Finset.mem_erase]
  by_cases hxf : x = first
  · subst hxf; simp [hf]
  · by_cases hxl : x = last
    · subst hxl; simp [hl]
    · simp [hxf, hxl]

private theorem orderSupportBetween_ne_nil (S : Finset β) (first last : β) :
    orderSupportBetween S first last ≠ [] :=
  List.cons_ne_nil _ _

private theorem orderSupportBetween_head (S : Finset β) (first last : β) :
    (orderSupportBetween S first last).head (orderSupportBetween_ne_nil S first last) = first :=
  rfl

private theorem orderSupportBetween_getLast (S : Finset β) (first last : β) :
    (orderSupportBetween S first last).getLast (orderSupportBetween_ne_nil S first last) =
      last := by
  simp [orderSupportBetween]

/-- State of Algorithm 1 (`algo:opt`, `main.tex:398-441`): the already-output BWT prefix and the
stack of pending Parikh vectors (head = top of stack). -/
@[ext]
structure OptBWTState (β : Type*) where
  /-- Characters emitted to the optimal BWT so far. -/
  output : List β
  /-- Pending stack of Parikh vectors (`stack.head?` is `Stack.top()`). -/
  stack : List (β →₀ ℕ)

/-- Back-propagate border choices down a non-empty stack of Parikh vectors ending at character `c`,
emitting the corresponding BWT segment (`Algorithm 1` line 15, `main.tex:402-404, 433`). -/
@[expose] def flushStackBWT : List (β →₀ ℕ) → β → List β
  | [], _ => []
  | [P], c => expandParikh P (orderSupportEnding P.support c)
  | P :: Q :: rest, c =>
    let cand := (Q.support ∩ P.support).erase c
    let prev : β := if h : cand.Nonempty then cand.min' h else c
    flushStackBWT (Q :: rest) prev ++ expandParikh P (orderSupportBetween P.support prev c)

/-- Process a single Parikh vector `P` in Algorithm 1 (`algo:opt`, `main.tex:415-438`). -/
@[expose] def processParikh (st : OptBWTState β) (P : β →₀ ℕ) : OptBWTState β :=
  match st.stack with
  | [] =>
    if P.support.card ≤ 1 then
      if hne : P.support.Nonempty then
        let a := P.support.min' hne
        ⟨st.output ++ List.replicate (P a) a, []⟩
      else st
    else
      match st.output.getLast? with
      | some x =>
        if 0 < P x then
          ⟨st.output ++ List.replicate (P x) x, [parikhErase P x]⟩
        else
          ⟨st.output, [P]⟩
      | none =>
        ⟨st.output, [P]⟩
  | T :: rest =>
    let I := T.support ∩ P.support
    if 2 ≤ I.card then
      ⟨st.output, P :: T :: rest⟩
    else if hI : I.Nonempty then
      let x := I.min' hI
      let out' := st.output ++ flushStackBWT (T :: rest) x ++ List.replicate (P x) x
      let P' := parikhErase P x
      if P'.support.Nonempty then ⟨out', [P']⟩ else ⟨out', []⟩
    else
      let out' :=
        if hT : T.support.Nonempty then
          st.output ++ flushStackBWT (T :: rest) (T.support.min' hT)
        else st.output
      if P.support.card ≤ 1 then
        if hne : P.support.Nonempty then
          let a := P.support.min' hne
          ⟨out' ++ List.replicate (P a) a, []⟩
        else ⟨out', []⟩
      else
        ⟨out', [P]⟩

/-- Finalize Algorithm 1 after scanning all Parikh vectors by flushing any remaining stack. -/
@[expose] def finishOptBWT (st : OptBWTState β) : List β :=
  match st.stack with
  | [] => st.output
  | T :: rest =>
    if hT : T.support.Nonempty then
      st.output ++ flushStackBWT (T :: rest) (T.support.min' hT)
    else st.output

/-- Run Algorithm 1 (`algo:opt`, `main.tex:415-438`) over a list of Parikh vectors `Ps`. -/
@[expose] def algoOpt (Ps : List (β →₀ ℕ)) : List β :=
  finishOptBWT (Ps.foldl processParikh ⟨[], []⟩)

/-- Express `algoOpt Ps` directly as finalizing the left fold of `processParikh`. -/
theorem algoOpt_eq_finish_foldl (Ps : List (β →₀ ℕ)) :
    algoOpt Ps = finishOptBWT (Ps.foldl processParikh ⟨[], []⟩) :=
  rfl

/-- Compute the optimal BWT (`optBWT`) of a string collection `M` using its SAP-array
(`Section 3.1`, `main.tex:351, 394-441`). -/
@[expose] def optBWT {α : Type*} [LinearOrder α] {k : ℕ} (M : Fin k → List α) : List (WithBot α) :=
  algoOpt ((sapIntervals M).map parikhVec)

/-- Express `optBWT M` in terms of `algoOpt` on the SAP-interval Parikh vectors. -/
theorem optBWT_eq_algoOpt {α : Type*} [LinearOrder α] {k : ℕ} (M : Fin k → List α) :
    optBWT M = algoOpt ((sapIntervals M).map parikhVec) :=
  rfl

/-- Compute the optimal BWT of a string collection `M` using its reduced SAP-array
(`Section 3`, `main.tex:348-351`). -/
@[expose] def optBWTFromReducedSap {α : Type*} [LinearOrder α] {k : ℕ} (M : Fin k → List α) :
    List (WithBot α) :=
  algoOpt ((reducedSapIntervals M).map parikhVec)

/-- Semantic step of `processParikh` on an empty stack and a monochromatic Parikh vector
(`Algorithm 1` lines 2–3). -/
theorem processParikh_empty_singleton (out : List β) (P : β →₀ ℕ) (a : β)
    (hsupp : P.support = {a}) :
    processParikh ⟨out, []⟩ P = ⟨out ++ List.replicate (P a) a, []⟩ := by
  unfold processParikh
  have hcard : P.support.card ≤ 1 := by simp [hsupp]
  have hne : P.support.Nonempty := by simp [hsupp]
  have hmin : P.support.min' hne = a := by simp [hsupp]
  simp [hcard, hne, hmin]

/-- Semantic step of `processParikh` on the initial empty state with an interesting Parikh vector
(`Algorithm 1` line 8). -/
theorem processParikh_empty_nil (P : β →₀ ℕ) (hcard : 2 ≤ P.support.card) :
    processParikh ⟨[], []⟩ P = ⟨[], [P]⟩ := by
  unfold processParikh
  have hle : ¬ P.support.card ≤ 1 := by omega
  simp [hle]

/-- Semantic step of `processParikh` on an empty stack when `P` matches the last emitted character
(`Algorithm 1` lines 5–8). -/
theorem processParikh_empty_hit (out : List β) (P : β →₀ ℕ) (x : β)
    (hcard : 2 ≤ P.support.card) (hlast : out.getLast? = some x) (hpos : 0 < P x) :
    processParikh ⟨out, []⟩ P = ⟨out ++ List.replicate (P x) x, [parikhErase P x]⟩ := by
  unfold processParikh
  have hle : ¬ P.support.card ≤ 1 := by omega
  simp [hle, hlast, hpos]

/-- Semantic step of `processParikh` on an empty stack when `P` does not match the last emitted
character (`Algorithm 1` line 8). -/
theorem processParikh_empty_miss (out : List β) (P : β →₀ ℕ) (x : β)
    (hcard : 2 ≤ P.support.card) (hlast : out.getLast? = some x) (hzero : P x = 0) :
    processParikh ⟨out, []⟩ P = ⟨out, [P]⟩ := by
  unfold processParikh
  have hle : ¬ P.support.card ≤ 1 := by omega
  simp [hle, hlast, hzero]

/-- Semantic step of `processParikh` pushing `P` onto a nonempty stack when `|T ∩ P| ≥ 2`
(`Algorithm 1` line 18). -/
theorem processParikh_stack_push (out : List β) (T : β →₀ ℕ) (rest : List (β →₀ ℕ)) (P : β →₀ ℕ)
    (hI : 2 ≤ (T.support ∩ P.support).card) :
    processParikh ⟨out, T :: rest⟩ P = ⟨out, P :: T :: rest⟩ := by
  unfold processParikh
  simp [hI]

/-- Semantic step of `processParikh` flushing a nonempty stack on a singleton intersection `{x}`
when `P` retains remaining characters after erasing `x` (`Algorithm 1` lines 11–18). -/
theorem processParikh_stack_inter_singleton_nonempty (out : List β) (T : β →₀ ℕ)
    (rest : List (β →₀ ℕ)) (P : β →₀ ℕ) (x : β)
    (hI : T.support ∩ P.support = {x}) (hrem : (parikhErase P x).support.Nonempty) :
    processParikh ⟨out, T :: rest⟩ P =
      ⟨out ++ flushStackBWT (T :: rest) x ++ List.replicate (P x) x, [parikhErase P x]⟩ := by
  unfold processParikh
  have hcard : ¬ 2 ≤ (T.support ∩ P.support).card := by simp [hI]
  have hne : (T.support ∩ P.support).Nonempty := by simp [hI]
  have hmin : (T.support ∩ P.support).min' hne = x := by simp [hI]
  simp only [hcard, ↓reduceIte, hne, ↓reduceDIte, hmin, hrem]

/-- Semantic step of `processParikh` flushing a nonempty stack on a singleton intersection `{x}`
when `P` is completely consumed by `x` (`Algorithm 1` lines 11–17). -/
theorem processParikh_stack_inter_singleton_empty (out : List β) (T : β →₀ ℕ)
    (rest : List (β →₀ ℕ)) (P : β →₀ ℕ) (x : β)
    (hI : T.support ∩ P.support = {x}) (hrem : ¬ (parikhErase P x).support.Nonempty) :
    processParikh ⟨out, T :: rest⟩ P =
      ⟨out ++ flushStackBWT (T :: rest) x ++ List.replicate (P x) x, []⟩ := by
  unfold processParikh
  have hcard : ¬ 2 ≤ (T.support ∩ P.support).card := by simp [hI]
  have hne : (T.support ∩ P.support).Nonempty := by simp [hI]
  have hmin : (T.support ∩ P.support).min' hne = x := by simp [hI]
  simp only [hcard, ↓reduceIte, hne, ↓reduceDIte, hmin, hrem]

/-- Semantic equation for flushing a singleton stack `[P]` ending at `c`. -/
theorem flushStackBWT_singleton_eq (P : β →₀ ℕ) (c : β) (mid : List β)
    (hsort : (P.support.erase c).sort (· ≤ ·) = mid) :
    flushStackBWT [P] c = expandParikh P (mid ++ [c]) := by
  simp [flushStackBWT, orderSupportEnding, hsort]

/-- Semantic equation for flushing a stack `P :: Q :: rest` ending at `c` when the unique
back-propagated border character is `prev`. -/
theorem flushStackBWT_cons_cons_eq (P Q : β →₀ ℕ) (rest : List (β →₀ ℕ)) (c prev : β)
    (mid : List β) (hcand : (Q.support ∩ P.support).erase c = {prev})
    (hsort : ((P.support.erase prev).erase c).sort (· ≤ ·) = mid) :
    flushStackBWT (P :: Q :: rest) c =
      flushStackBWT (Q :: rest) prev ++ expandParikh P (prev :: (mid ++ [c])) := by
  have hne : ((Q.support ∩ P.support).erase c).Nonempty := by simp [hcand]
  have hmin : ((Q.support ∩ P.support).erase c).min' hne = prev := by simp [hcand]
  conv_lhs => unfold flushStackBWT; unfold orderSupportBetween
  simp only [hne, ↓reduceDIte, hmin, hsort]

/-- Predicate stating that `out` is the concatenation of a valid duplicate-free grouped tuple
ordering of `Ps`. -/
def IsValidTupleExpansion (Ps : List (β →₀ ℕ)) (out : List β) : Prop :=
  ∃ (ords : List (List β)) (hlen : ords.length = Ps.length),
    (∀ (i : ℕ) (hi : i < Ps.length),
      (ords[i]'(hlen ▸ hi)).Nodup ∧
      (ords[i]'(hlen ▸ hi)).toFinset = (Ps[i]'hi).support) ∧
    out = (List.zipWith expandParikh Ps ords).flatten

private theorem isValidTupleExpansion_append {Ps : List (β →₀ ℕ)} {P : β →₀ ℕ}
    {out : List β} {ord : List β}
    (hexp : IsValidTupleExpansion Ps out)
    (hnd : ord.Nodup) (hsupp : ord.toFinset = P.support) :
    IsValidTupleExpansion (Ps ++ [P]) (out ++ expandParikh P ord) := by
  rcases hexp with ⟨ords, hlen, hvalid, hout⟩
  refine ⟨ords ++ [ord], by simp [hlen], ?_, ?_⟩
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < Ps.length
    · have h1 : (ords ++ [ord])[i]'(by simp [hlen]; omega) = ords[i]'(by omega) :=
        List.getElem_append_left (by omega)
      have h2 : (Ps ++ [P])[i]'(by simp; omega) = Ps[i]'hlt := List.getElem_append_left hlt
      rw [h1, h2]
      exact hvalid i hlt
    · have hi_eq : i = Ps.length := by omega
      subst hi_eq
      have h1 : (ords ++ [ord])[Ps.length]'(by simp [hlen]) = ord := by
        simp [List.getElem_append_right (le_of_eq hlen), hlen]
      have h2 : (Ps ++ [P])[Ps.length]'(by simp) = P := by
        simp [List.getElem_append_right le_rfl]
      rw [h1, h2]
      exact ⟨hnd, hsupp⟩
  · rw [hout, List.zipWith_append (h := hlen.symm)]
    simp

/-- Stack invariant for `Algorithm 1`: every stack element has nonempty support, and adjacent
elements share at least two characters. -/
private def StackInv : List (β →₀ ℕ) → Prop
  | [] => True
  | [P] => P.support.Nonempty
  | P :: Q :: rest => P.support.Nonempty ∧ 2 ≤ (Q.support ∩ P.support).card ∧ StackInv (Q :: rest)

private theorem stackInv_head_nonempty {T : β →₀ ℕ} {rest : List (β →₀ ℕ)}
    (h : StackInv (T :: rest)) : T.support.Nonempty := by
  cases rest with
  | nil => exact h
  | cons _ _ => exact h.1

private theorem flushStackBWT_ne_nil {stack : List (β →₀ ℕ)} (hinv : StackInv stack)
    {T : β →₀ ℕ} {rest : List (β →₀ ℕ)} (hstk : stack = T :: rest)
    {c : β} (hc : c ∈ T.support) :
    flushStackBWT stack c ≠ [] := by
  subst hstk
  cases rest with
  | nil =>
    unfold flushStackBWT
    exact expandParikh_ne_nil T (orderSupportEnding_ne_nil T.support c) (fun a ha ↦ by
      have hm : a ∈ T.support := by
        rw [← orderSupportEnding_toFinset T.support hc, List.mem_toFinset]; exact ha
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm))
  | cons Q rest' =>
    have hcard : 2 ≤ (Q.support ∩ T.support).card := hinv.2.1
    have hcand_ne : ((Q.support ∩ T.support).erase c).Nonempty := by
      rw [← Finset.card_pos]
      have hge := Finset.pred_card_le_card_erase (s := Q.support ∩ T.support) (a := c)
      omega
    have hprev_mem := Finset.min'_mem _ hcand_ne
    have hprev_T : ((Q.support ∩ T.support).erase c).min' hcand_ne ∈ T.support :=
      (Finset.mem_inter.mp (Finset.mem_erase.mp hprev_mem).2).2
    have hright_ne : expandParikh T
        (orderSupportBetween T.support (((Q.support ∩ T.support).erase c).min' hcand_ne) c) ≠ [] :=
      expandParikh_ne_nil T (orderSupportBetween_ne_nil _ _ _) (fun a ha ↦ by
        have hm : a ∈ T.support := by
          rw [← orderSupportBetween_toFinset T.support hprev_T hc, List.mem_toFinset]; exact ha
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm))
    simp only [flushStackBWT, hcand_ne, ↓reduceDIte]
    exact List.append_ne_nil_of_right_ne_nil _ hright_ne

private theorem flushStackBWT_getLast {stack : List (β →₀ ℕ)} (hinv : StackInv stack)
    {T : β →₀ ℕ} {rest : List (β →₀ ℕ)} (hstk : stack = T :: rest)
    {c : β} (hc : c ∈ T.support) :
    (flushStackBWT stack c).getLast (flushStackBWT_ne_nil hinv hstk hc) = c := by
  subst hstk
  cases rest with
  | nil =>
    have hpos : ∀ a ∈ orderSupportEnding T.support c, 0 < T a := fun a ha ↦ by
      have hm : a ∈ T.support := by
        rw [← orderSupportEnding_toFinset T.support hc, List.mem_toFinset]; exact ha
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
    have hlast := expandParikh_getLast T (orderSupportEnding_ne_nil T.support c) hpos
    rw [orderSupportEnding_getLast] at hlast
    exact hlast
  | cons Q rest' =>
    have hcard : 2 ≤ (Q.support ∩ T.support).card := hinv.2.1
    have hcand_ne : ((Q.support ∩ T.support).erase c).Nonempty := by
      rw [← Finset.card_pos]
      have hge := Finset.pred_card_le_card_erase (s := Q.support ∩ T.support) (a := c)
      omega
    let prev := ((Q.support ∩ T.support).erase c).min' hcand_ne
    have hprev_mem := Finset.min'_mem _ hcand_ne
    have hprev_T : prev ∈ T.support :=
      (Finset.mem_inter.mp (Finset.mem_erase.mp hprev_mem).2).2
    have hpos : ∀ a ∈ orderSupportBetween T.support prev c, 0 < T a := fun a ha ↦ by
      have hm : a ∈ T.support := by
        rw [← orderSupportBetween_toFinset T.support hprev_T hc, List.mem_toFinset]; exact ha
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
    have hright_ne : expandParikh T (orderSupportBetween T.support prev c) ≠ [] :=
      expandParikh_ne_nil T (orderSupportBetween_ne_nil _ _ _) hpos
    have hfl_eq : flushStackBWT (T :: Q :: rest') c =
        flushStackBWT (Q :: rest') prev ++
          expandParikh T (orderSupportBetween T.support prev c) := by
      simp only [flushStackBWT, hcand_ne, ↓reduceDIte, prev]
    have hgetLast : (flushStackBWT (T :: Q :: rest') c).getLast (flushStackBWT_ne_nil hinv rfl hc) =
        (flushStackBWT (Q :: rest') prev ++
          expandParikh T (orderSupportBetween T.support prev c)).getLast
          (List.append_ne_nil_of_right_ne_nil _ hright_ne) := by
      simp only [hfl_eq]
    rw [hgetLast, List.getLast_append_of_ne_nil _ hright_ne,
      expandParikh_getLast T (orderSupportBetween_ne_nil _ _ _) hpos, orderSupportBetween_getLast]

/-- Full loop invariant for `Algorithm 1` after processing `Ps : List (β →₀ ℕ)`. -/
private def AlgoOptInv (Ps : List (β →₀ ℕ)) (st : OptBWTState β) : Prop :=
  let Ts := Ps.map Finsupp.support
  let m := optMatches Ts
  let S := optEndSet Ts
  let B := sumSupportCard Ts
  (Ps = [] ∧ st.output = [] ∧ st.stack = []) ∨
  (st.stack = [] ∧ ∃ hne : st.output ≠ [],
    S = {st.output.getLast hne} ∧
    numRuns st.output + m = B ∧
    IsValidTupleExpansion Ps st.output) ∨
  (∃ T rest, st.stack = T :: rest ∧ StackInv (T :: rest) ∧ T.support = S ∧
    ∀ c ∈ T.support,
      numRuns (st.output ++ flushStackBWT (T :: rest) c) + m = B ∧
      IsValidTupleExpansion Ps (st.output ++ flushStackBWT (T :: rest) c))

private theorem numRuns_expandParikh_of_nodup_toFinset (P : β →₀ ℕ) {ord : List β}
    (hnd : ord.Nodup) (hsupp : ord.toFinset = P.support) :
    numRuns (expandParikh P ord) = P.support.card := by
  have hpos : ∀ a ∈ ord, 0 < P a := fun a ha ↦ by
    have hm : a ∈ P.support := by rw [← hsupp, List.mem_toFinset]; exact ha
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
  rw [expandParikh_numRuns P hnd hpos, ← hsupp, List.toFinset_card_of_nodup hnd]

omit [LinearOrder β] in
private theorem replicate_head_eq {n : ℕ} {a : β} (hne : List.replicate n a ≠ []) :
    (List.replicate n a).head hne = a := by
  cases n with
  | zero => exact absurd rfl hne
  | succ m => rfl

private theorem processParikh_from_empty_stack {Ps : List (β →₀ ℕ)} {out : List β} {P : β →₀ ℕ}
    (hout_ne : out ≠ []) (hP : P.support.Nonempty)
    (hS_inter : optEndSet (Ps.map Finsupp.support) ∩ P.support = {out.getLast hout_ne} ∩ P.support)
    (hruns : numRuns out + optMatches (Ps.map Finsupp.support) =
      sumSupportCard (Ps.map Finsupp.support))
    (hexp : IsValidTupleExpansion Ps out) :
    AlgoOptInv (Ps ++ [P]) (processParikh ⟨out, []⟩ P) := by
  have hdp_eq : optDP (Ps.map Finsupp.support ++ [P.support]) =
      dpStep (optMatches (Ps.map Finsupp.support), {out.getLast hout_ne}) P.support := by
    rw [optDP_append_singleton]
    have hpair : optDP (Ps.map Finsupp.support) =
        (optMatches (Ps.map Finsupp.support), optEndSet (Ps.map Finsupp.support)) := rfl
    rw [hpair]
    unfold dpStep
    dsimp only
    rw [hS_inter]
  unfold AlgoOptInv
  simp only [List.map_append, List.map_singleton, sumSupportCard_append, sumSupportCard_singleton,
    optMatches, optEndSet, hdp_eq]
  unfold processParikh dpStep
  dsimp only
  by_cases hU1 : P.support.card ≤ 1
  · simp only [hU1, ↓reduceIte, hP, ↓reduceDIte]
    have ha_mem : P.support.min' hP ∈ P.support := Finset.min'_mem P.support hP
    have hU_eq : P.support = {P.support.min' hP} := by
      ext y
      simp only [Finset.mem_singleton]
      exact ⟨fun hy ↦ Finset.card_le_one.mp hU1 y hy _ ha_mem, fun h ↦ h ▸ ha_mem⟩
    have hPa : 0 < P (P.support.min' hP) :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha_mem)
    have hrep_ne : List.replicate (P (P.support.min' hP)) (P.support.min' hP) ≠ [] := by
      cases h : P (P.support.min' hP) with
      | zero => omega
      | succ n => simp [List.replicate_succ]
    have hrep_runs : numRuns (List.replicate (P (P.support.min' hP)) (P.support.min' hP)) = 1 := by
      cases h : P (P.support.min' hP) with
      | zero => omega
      | succ n => exact numRuns_replicate_succ n _
    have hrep_head :
        (List.replicate (P (P.support.min' hP)) (P.support.min' hP)).head hrep_ne =
          P.support.min' hP :=
      replicate_head_eq hrep_ne
    have hrep_last :
        (List.replicate (P (P.support.min' hP)) (P.support.min' hP)).getLast hrep_ne =
          P.support.min' hP :=
      List.getLast_replicate hrep_ne
    have hrep_exp : List.replicate (P (P.support.min' hP)) (P.support.min' hP) =
        expandParikh P [P.support.min' hP] :=
      (expandParikh_singleton P (P.support.min' hP)).symm
    have hconcat := numRuns_append_add_match hout_ne hrep_ne
    rw [hrep_head, hrep_runs] at hconcat
    have hne' : out ++ List.replicate (P (P.support.min' hP)) (P.support.min' hP) ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ hrep_ne
    have hlast' :
        (out ++ List.replicate (P (P.support.min' hP)) (P.support.min' hP)).getLast hne' =
          P.support.min' hP := by
      rw [List.getLast_append_of_ne_nil _ hrep_ne, hrep_last]
    have hUcard : P.support.card = 1 := by
      have hpos : 1 ≤ P.support.card := Finset.card_pos.mpr hP
      omega
    have hexp' : IsValidTupleExpansion (Ps ++ [P])
        (out ++ List.replicate (P (P.support.min' hP)) (P.support.min' hP)) := by
      rw [hrep_exp]
      exact isValidTupleExpansion_append hexp (List.nodup_singleton _) (by
        ext y
        simp only [List.mem_toFinset, List.mem_singleton]
        exact ⟨fun h ↦ h ▸ ha_mem, fun hy ↦ Finset.card_le_one.mp hU1 y hy _ ha_mem⟩)
    unfold optMatches at hruns
    right; left
    refine ⟨trivial, hne', ?_, ?_, hexp'⟩
    · split_ifs <;> rw [hlast'] <;> exact hU_eq
    · by_cases hxa : out.getLast hout_ne = P.support.min' hP
      · have hI_ne : ({out.getLast hout_ne} ∩ P.support).Nonempty :=
          ⟨P.support.min' hP, Finset.mem_inter.mpr ⟨by simp [hxa], ha_mem⟩⟩
        simp only [hI_ne, ↓reduceIte]
        have hif : (if out.getLast hout_ne = P.support.min' hP then 1 else 0) = 1 := by simp [hxa]
        rw [hif] at hconcat
        omega
      · have hI_empty : ¬ ({out.getLast hout_ne} ∩ P.support).Nonempty := by
          rintro ⟨y, hy⟩
          rcases Finset.mem_inter.mp hy with ⟨hyx, hyU⟩
          rw [Finset.mem_singleton] at hyx
          rw [hU_eq, Finset.mem_singleton] at hyU
          exact hxa (hyx.symm.trans hyU)
        simp only [hI_empty, ↓reduceIte]
        have hif : (if out.getLast hout_ne = P.support.min' hP then 1 else 0) = 0 := by simp [hxa]
        rw [hif] at hconcat
        omega
  · have hU2 : 2 ≤ P.support.card := by omega
    unfold optMatches at hruns
    simp only [hU1, ↓reduceIte, List.getLast?_eq_some_getLast hout_ne]
    by_cases hxU : out.getLast hout_ne ∈ P.support
    · have hPx : 0 < P (out.getLast hout_ne) :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hxU)
      have hI_eq : {out.getLast hout_ne} ∩ P.support = {out.getLast hout_ne} := by
        ext y; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hxU⟩⟩
      have hI_card : ({out.getLast hout_ne} ∩ P.support).card = 1 := by simp [hI_eq]
      simp only [hPx, ↓reduceIte, hI_card, one_ne_zero]
      right; right
      refine ⟨parikhErase P (out.getLast hout_ne), [], rfl, ?_, ?_, ?_⟩
      · change (parikhErase P (out.getLast hout_ne)).support.Nonempty
        rw [parikhErase_support, ← Finset.card_pos, Finset.card_erase_of_mem hxU]
        omega
      · rw [parikhErase_support, hI_eq, Finset.sdiff_singleton_eq_erase]
      · intro c hc
        rw [parikhErase_support] at hc
        have hcx : c ≠ out.getLast hout_ne := (Finset.mem_erase.mp hc).1
        have hcU : c ∈ P.support := (Finset.mem_erase.mp hc).2
        let ord0 := orderSupportEnding (parikhErase P (out.getLast hout_ne)).support c
        have hx_not_ord0 : out.getLast hout_ne ∉ ord0 := by
          intro hmem
          have hm : out.getLast hout_ne ∈ (parikhErase P (out.getLast hout_ne)).support := by
            rw [← orderSupportEnding_toFinset (parikhErase P (out.getLast hout_ne)).support
              (parikhErase_support P _ ▸ Finset.mem_erase.mpr ⟨hcx, hcU⟩), List.mem_toFinset]
            exact hmem
          rw [parikhErase_support] at hm
          exact (Finset.mem_erase.mp hm).1 rfl
        have hord_nd : (out.getLast hout_ne :: ord0).Nodup :=
          List.nodup_cons.mpr ⟨hx_not_ord0, orderSupportEnding_nodup _ _⟩
        have hord_supp : (out.getLast hout_ne :: ord0).toFinset = P.support := by
          rw [List.toFinset_cons, orderSupportEnding_toFinset _
            (parikhErase_support P _ ▸ Finset.mem_erase.mpr ⟨hcx, hcU⟩),
            parikhErase_support, Finset.insert_erase hxU]
        have hrew : out ++ List.replicate (P (out.getLast hout_ne)) (out.getLast hout_ne) ++
            flushStackBWT [parikhErase P (out.getLast hout_ne)] c =
            out ++ expandParikh P (out.getLast hout_ne :: ord0) := by
          rw [List.append_assoc]
          congr 1
          exact expandParikh_cons_erase P hx_not_ord0
        rw [hrew]
        have hexp_pos : ∀ a ∈ out.getLast hout_ne :: ord0, 0 < P a := fun a ha ↦ by
          have hm : a ∈ P.support := by rw [← hord_supp, List.mem_toFinset]; exact ha
          exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
        have hexp_ne : expandParikh P (out.getLast hout_ne :: ord0) ≠ [] :=
          expandParikh_ne_nil P (List.cons_ne_nil _ ord0) hexp_pos
        have hexp_head : (expandParikh P (out.getLast hout_ne :: ord0)).head hexp_ne =
            out.getLast hout_ne :=
          expandParikh_head P (List.cons_ne_nil _ ord0) hexp_pos
        have hexp_runs : numRuns (expandParikh P (out.getLast hout_ne :: ord0)) = P.support.card :=
          numRuns_expandParikh_of_nodup_toFinset P hord_nd hord_supp
        have hconcat := numRuns_append_add_match hout_ne hexp_ne
        rw [hexp_head, hexp_runs] at hconcat
        have hif : (if out.getLast hout_ne = out.getLast hout_ne then 1 else 0) = 1 := by simp
        rw [hif] at hconcat
        exact ⟨by omega, isValidTupleExpansion_append hexp hord_nd hord_supp⟩
    · have hPx : ¬ 0 < P (out.getLast hout_ne) := by
        have h0 : P (out.getLast hout_ne) = 0 := Finsupp.notMem_support_iff.mp hxU
        omega
      have hI_empty : {out.getLast hout_ne} ∩ P.support = ∅ := by
        ext y; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hyU⟩
        exact hxU hyU
      have hI_card : ({out.getLast hout_ne} ∩ P.support).card = 0 := by simp [hI_empty]
      simp only [hPx, ↓reduceIte, hI_card]
      right; right
      refine ⟨P, [], rfl, hP, rfl, ?_⟩
      intro c hc
      let ord := orderSupportEnding P.support c
      have hnd : ord.Nodup := orderSupportEnding_nodup P.support c
      have hsupp : ord.toFinset = P.support := orderSupportEnding_toFinset P.support hc
      have hpos : ∀ a ∈ ord, 0 < P a := fun a ha ↦ by
        have hm : a ∈ P.support := by rw [← hsupp, List.mem_toFinset]; exact ha
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
      have hexp_ne : expandParikh P ord ≠ [] :=
        expandParikh_ne_nil P (orderSupportEnding_ne_nil P.support c) hpos
      have hhead_mem : (expandParikh P ord).head hexp_ne ∈ P.support := by
        have hm : (expandParikh P ord).head hexp_ne ∈ ord := by
          rw [expandParikh_head P (orderSupportEnding_ne_nil P.support c) hpos]
          exact List.head_mem _
        rw [← hsupp, List.mem_toFinset]
        exact hm
      have hhead_ne : out.getLast hout_ne ≠ (expandParikh P ord).head hexp_ne := fun h ↦
        hxU (h ▸ hhead_mem)
      have hconcat := numRuns_append_add_match hout_ne hexp_ne
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hhead_ne), add_zero,
        numRuns_expandParikh_of_nodup_toFinset P hnd hsupp] at hconcat
      change numRuns (out ++ expandParikh P ord) + _ = _ ∧ _
      exact ⟨by omega, isValidTupleExpansion_append hexp hnd hsupp⟩

private theorem processParikh_preserves_inv {Ps : List (β →₀ ℕ)} {st : OptBWTState β}
    (hinv : AlgoOptInv Ps st) {P : β →₀ ℕ} (hP : P.support.Nonempty) :
    AlgoOptInv (Ps ++ [P]) (processParikh st P) := by
  rcases hinv with ⟨hPs_nil, hout_nil, hstk_nil⟩ | ⟨hstk_nil, hout_ne, hS, hruns, hexp⟩ |
    ⟨T, rest, hstk_eq, hsinv, hT_eq, hflush⟩
  · -- Base case: `Ps = []`, `st = ⟨[], []⟩`.
    subst hPs_nil
    rcases st with ⟨out, stk⟩
    simp only at hout_nil hstk_nil
    subst hout_nil; subst hstk_nil
    unfold AlgoOptInv
    simp only [List.nil_append, List.map_cons, List.map_nil, sumSupportCard_singleton,
      optMatches, optEndSet, optDP_singleton]
    unfold processParikh
    dsimp only
    by_cases hU1 : P.support.card ≤ 1
    · simp only [hU1, ↓reduceIte, hP, ↓reduceDIte, List.nil_append]
      have ha_mem : P.support.min' hP ∈ P.support := Finset.min'_mem P.support hP
      have hU_eq : P.support = {P.support.min' hP} := by
        ext y; simp only [Finset.mem_singleton]
        exact ⟨fun hy ↦ Finset.card_le_one.mp hU1 y hy _ ha_mem, fun h ↦ h ▸ ha_mem⟩
      have hPa : 0 < P (P.support.min' hP) :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha_mem)
      have hrep_ne : List.replicate (P (P.support.min' hP)) (P.support.min' hP) ≠ [] := by
        cases h : P (P.support.min' hP) with
        | zero => omega
        | succ n => simp [List.replicate_succ]
      have hrep_runs :
          numRuns (List.replicate (P (P.support.min' hP)) (P.support.min' hP)) = 1 := by
        cases h : P (P.support.min' hP) with
        | zero => omega
        | succ n => exact numRuns_replicate_succ n _
      have hrep_last :
          (List.replicate (P (P.support.min' hP)) (P.support.min' hP)).getLast hrep_ne =
            P.support.min' hP :=
        List.getLast_replicate hrep_ne
      have hUcard : P.support.card = 1 := by
        have hpos : 1 ≤ P.support.card := Finset.card_pos.mpr hP
        omega
      right; left
      refine ⟨trivial, hrep_ne, by rw [hrep_last]; exact hU_eq, by omega, ?_⟩
      refine ⟨[[P.support.min' hP]], rfl, ?_, by simp [expandParikh_singleton]⟩
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      exact ⟨List.nodup_singleton _, by
        ext y
        simp only [List.getElem_cons_zero, List.mem_toFinset, List.mem_singleton]
        exact ⟨fun h ↦ h ▸ ha_mem, fun hy ↦ Finset.card_le_one.mp hU1 y hy _ ha_mem⟩⟩
    · simp only [hU1, ↓reduceIte, List.getLast?_nil]
      right; right
      refine ⟨P, [], rfl, hP, rfl, ?_⟩
      intro c hc
      simp only [List.nil_append, flushStackBWT, add_zero]
      have hnd := orderSupportEnding_nodup P.support c
      have hsupp := orderSupportEnding_toFinset P.support hc
      refine ⟨numRuns_expandParikh_of_nodup_toFinset P hnd hsupp, ?_⟩
      refine ⟨[orderSupportEnding P.support c], rfl, ?_, by simp⟩
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      exact ⟨hnd, hsupp⟩
  · -- Case 1: empty stack after nonempty prefix `Ps`.
    rcases st with ⟨out, stk⟩
    simp only at hstk_nil
    subst hstk_nil
    exact processParikh_from_empty_stack hout_ne hP (by rw [hS]) hruns hexp
  · -- Case 2: nonempty stack `T :: rest`.
    rcases st with ⟨out, stk⟩
    simp only at hstk_eq
    subst hstk_eq
    let Ts := Ps.map Finsupp.support
    let m := optMatches Ts
    have hdp_eq : optDP (Ts ++ [P.support]) = dpStep (m, T.support) P.support := by
      rw [optDP_append_singleton]
      have hpair : optDP Ts = (m, T.support) := Prod.ext rfl hT_eq.symm
      rw [hpair]
    by_cases hI2 : 2 ≤ (T.support ∩ P.support).card
    · -- Subcase 2a: `2 ≤ |(T ∩ P)|`, push `P` onto stack.
      have hU2 : ¬ P.support.card ≤ 1 := by
        have hle : (T.support ∩ P.support).card ≤ P.support.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      have hI_ne0 : (T.support ∩ P.support).card ≠ 0 := by omega
      have hI_ne1 : (T.support ∩ P.support).card ≠ 1 := by omega
      unfold AlgoOptInv
      simp only [List.map_append, List.map_singleton, sumSupportCard_append,
        sumSupportCard_singleton, optMatches, optEndSet]
      change (Ps ++ [P] = [] ∧ _ ∧ _) ∨ _ ∨ _
      rw [show Ps.map Finsupp.support ++ [P.support] = Ts ++ [P.support] from rfl, hdp_eq]
      unfold processParikh dpStep
      dsimp only
      simp only [hI2, ↓reduceIte, hU2, hI_ne0, hI_ne1]
      right; right
      refine ⟨P, T :: rest, rfl, ⟨hP, hI2, hsinv⟩, rfl, ?_⟩
      intro c hc
      have hcand_ne : ((T.support ∩ P.support).erase c).Nonempty := by
        rw [← Finset.card_pos]
        have hge := Finset.pred_card_le_card_erase (s := T.support ∩ P.support) (a := c)
        omega
      let prev := ((T.support ∩ P.support).erase c).min' hcand_ne
      have hprev_mem := Finset.min'_mem _ hcand_ne
      have hprev_ne : prev ≠ c := (Finset.mem_erase.mp hprev_mem).1
      have hprev_T : prev ∈ T.support :=
        (Finset.mem_inter.mp (Finset.mem_erase.mp hprev_mem).2).1
      have hprev_U : prev ∈ P.support :=
        (Finset.mem_inter.mp (Finset.mem_erase.mp hprev_mem).2).2
      rcases hflush prev hprev_T with ⟨hruns_prev, hexp_prev⟩
      let W := out ++ flushStackBWT (T :: rest) prev
      have hfl_ne : flushStackBWT (T :: rest) prev ≠ [] :=
        flushStackBWT_ne_nil hsinv rfl hprev_T
      have hW_ne : W ≠ [] := List.append_ne_nil_of_right_ne_nil _ hfl_ne
      have hW_last : W.getLast hW_ne = prev := by
        rw [List.getLast_append_of_ne_nil _ hfl_ne]
        exact flushStackBWT_getLast hsinv rfl hprev_T
      let ord := orderSupportBetween P.support prev c
      have hord_nd : ord.Nodup := orderSupportBetween_nodup P.support hprev_ne
      have hord_supp : ord.toFinset = P.support := orderSupportBetween_toFinset P.support hprev_U hc
      have hpos : ∀ a ∈ ord, 0 < P a := fun a ha ↦ by
        have hm : a ∈ P.support := by rw [← hord_supp, List.mem_toFinset]; exact ha
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
      have hV_ne : expandParikh P ord ≠ [] :=
        expandParikh_ne_nil P (orderSupportBetween_ne_nil P.support prev c) hpos
      have hV_head : (expandParikh P ord).head hV_ne = prev :=
        expandParikh_head P (orderSupportBetween_ne_nil P.support prev c) hpos
      have hV_runs : numRuns (expandParikh P ord) = P.support.card :=
        numRuns_expandParikh_of_nodup_toFinset P hord_nd hord_supp
      have hconcat := numRuns_append_add_match hW_ne hV_ne
      rw [hW_last, hV_head, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hV_runs] at hconcat
      have hrew : out ++ flushStackBWT (P :: T :: rest) c = W ++ expandParikh P ord := by
        simp only [flushStackBWT, hcand_ne, ↓reduceDIte, W, ord, prev, List.append_assoc]
      rw [hrew]
      change numRuns (W ++ expandParikh P ord) + ((optDP (Ps.map Finsupp.support)).1 + 1) = _ ∧ _
      change numRuns W + (optDP (Ps.map Finsupp.support)).1 =
        sumSupportCard (Ps.map Finsupp.support) at hruns_prev
      exact ⟨by omega, isValidTupleExpansion_append hexp_prev hord_nd hord_supp⟩
    · -- Subcase 2b/2c: `|(T ∩ P)| ≤ 1` — flush stack and reduce to empty-stack transition.
      by_cases hI_ne : (T.support ∩ P.support).Nonempty
      · -- Subcase 2b: `|(T ∩ P)| = 1`.
        have hI_card1 : (T.support ∩ P.support).card = 1 := by
          have hpos : 1 ≤ (T.support ∩ P.support).card := Finset.card_pos.mpr hI_ne
          omega
        let x := (T.support ∩ P.support).min' hI_ne
        have hx_I : x ∈ T.support ∩ P.support := Finset.min'_mem _ hI_ne
        have hI_eq : T.support ∩ P.support = {x} := by
          ext y; simp only [Finset.mem_singleton]
          exact ⟨fun hy ↦ Finset.card_le_one.mp (by omega) y hy x hx_I, fun h ↦ h ▸ hx_I⟩
        have hx_T : x ∈ T.support := (Finset.mem_inter.mp hx_I).1
        have hx_U : x ∈ P.support := (Finset.mem_inter.mp hx_I).2
        rcases hflush x hx_T with ⟨hruns_x, hexp_x⟩
        let W := out ++ flushStackBWT (T :: rest) x
        have hfl_ne : flushStackBWT (T :: rest) x ≠ [] := flushStackBWT_ne_nil hsinv rfl hx_T
        have hW_ne : W ≠ [] := List.append_ne_nil_of_right_ne_nil _ hfl_ne
        have hW_last : W.getLast hW_ne = x := by
          rw [List.getLast_append_of_ne_nil _ hfl_ne]
          exact flushStackBWT_getLast hsinv rfl hx_T
        have hPx : 0 < P x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx_U)
        have hproc_eq : processParikh ⟨out, T :: rest⟩ P = processParikh ⟨W, []⟩ P := by
          unfold processParikh
          dsimp only
          simp only [hI2, ↓reduceIte, hI_ne, ↓reduceDIte]
          by_cases hU1 : P.support.card ≤ 1
          · have hU_eq : P.support = {x} := by
              ext y; simp only [Finset.mem_singleton]
              exact ⟨fun hy ↦ Finset.card_le_one.mp hU1 y hy x hx_U, fun h ↦ h ▸ hx_U⟩
            have hP'_empty : ¬ (parikhErase P x).support.Nonempty := by
              rw [parikhErase_support, hU_eq, Finset.erase_singleton]
              exact Finset.not_nonempty_empty
            have hmin_eq : P.support.min' hP = x := by simp [hU_eq]
            simp only [hP'_empty, ↓reduceIte, hU1, hP, ↓reduceDIte, hmin_eq, W, x]
          · have hU2 : 2 ≤ P.support.card := by omega
            have hP'_ne : (parikhErase P x).support.Nonempty := by
              rw [parikhErase_support, ← Finset.card_pos, Finset.card_erase_of_mem hx_U]
              omega
            simp only [hP'_ne, ↓reduceIte, hU1, List.getLast?_eq_some_getLast hW_ne, hW_last, hPx,
              W, x]
        rw [hproc_eq]
        have hS_inter : optEndSet Ts ∩ P.support = {W.getLast hW_ne} ∩ P.support := by
          rw [← hT_eq, hW_last, hI_eq]
          ext y; simp only [Finset.mem_inter, Finset.mem_singleton]
          exact ⟨fun h ↦ ⟨h, h ▸ hx_U⟩, fun h ↦ h.1⟩
        exact processParikh_from_empty_stack hW_ne hP hS_inter hruns_x hexp_x
      · -- Subcase 2c: `T ∩ P = ∅`.
        have hT_ne : T.support.Nonempty := stackInv_head_nonempty hsinv
        let x := T.support.min' hT_ne
        have hx_T : x ∈ T.support := Finset.min'_mem T.support hT_ne
        have hx_not_U : x ∉ P.support := fun hxU ↦ hI_ne ⟨x, Finset.mem_inter.mpr ⟨hx_T, hxU⟩⟩
        rcases hflush x hx_T with ⟨hruns_x, hexp_x⟩
        let W := out ++ flushStackBWT (T :: rest) x
        have hfl_ne : flushStackBWT (T :: rest) x ≠ [] := flushStackBWT_ne_nil hsinv rfl hx_T
        have hW_ne : W ≠ [] := List.append_ne_nil_of_right_ne_nil _ hfl_ne
        have hW_last : W.getLast hW_ne = x := by
          rw [List.getLast_append_of_ne_nil _ hfl_ne]
          exact flushStackBWT_getLast hsinv rfl hx_T
        have hPx0 : ¬ 0 < P x := by
          have h0 : P x = 0 := Finsupp.notMem_support_iff.mp hx_not_U
          omega
        have hproc_eq : processParikh ⟨out, T :: rest⟩ P = processParikh ⟨W, []⟩ P := by
          unfold processParikh
          dsimp only
          simp only [hI2, ↓reduceIte, hI_ne, ↓reduceDIte, hT_ne]
          by_cases hU1 : P.support.card ≤ 1
          · simp only [hU1, ↓reduceIte, hP, ↓reduceDIte, W, x]
          · simp only [hU1, ↓reduceIte, List.getLast?_eq_some_getLast hW_ne, hW_last, hPx0, W, x]
        rw [hproc_eq]
        have hS_inter : optEndSet Ts ∩ P.support = {W.getLast hW_ne} ∩ P.support := by
          rw [← hT_eq, hW_last]
          have hI_empty : T.support ∩ P.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI_ne
          rw [hI_empty]
          ext y; simp only [Finset.notMem_empty, Finset.mem_inter, Finset.mem_singleton, false_iff]
          rintro ⟨rfl, hyU⟩
          exact hx_not_U hyU
        exact processParikh_from_empty_stack hW_ne hP hS_inter hruns_x hexp_x

private theorem foldl_processParikh_inv (Ps : List (β →₀ ℕ))
    (hPs : ∀ P ∈ Ps, P.support.Nonempty) :
    AlgoOptInv Ps (Ps.foldl processParikh ⟨[], []⟩) := by
  induction Ps using List.reverseRecOn with
  | nil =>
    exact Or.inl ⟨rfl, rfl, rfl⟩
  | append_singleton Ps P ih =>
    have hPs' : ∀ Q ∈ Ps, Q.support.Nonempty := fun Q hQ ↦ hPs Q (List.mem_append_left [P] hQ)
    have hP : P.support.Nonempty := hPs P (List.mem_append_right Ps List.mem_cons_self)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact processParikh_preserves_inv (ih hPs') hP

/-- **Exact Run-Count Identity of Algorithm 1**: On any list of nonempty Parikh vectors `Ps`,
`algoOpt Ps` achieves the exact DP optimum `sumSupportCard - optMatches`
(`Section 3.1`, `Algorithm 1`, `main.tex:394-441`). -/
theorem algoOpt_numRuns_add_optMatches (Ps : List (β →₀ ℕ))
    (hPs : ∀ P ∈ Ps, P.support.Nonempty) :
    numRuns (algoOpt Ps) + optMatches (Ps.map Finsupp.support) =
      sumSupportCard (Ps.map Finsupp.support) := by
  have hinv := foldl_processParikh_inv Ps hPs
  unfold algoOpt
  rcases hinv with ⟨hPs_nil, _, _⟩ | ⟨hstk_nil, _, _, hruns, _⟩ |
    ⟨T, rest, hstk_eq, hsinv, _, hflush⟩
  · subst hPs_nil
    simp [finishOptBWT, optMatches, sumSupportCard]
  · simp [finishOptBWT, hstk_nil, hruns]
  · have hT_ne : T.support.Nonempty := stackInv_head_nonempty hsinv
    simp only [finishOptBWT, hstk_eq, hT_ne, ↓reduceDIte]
    exact (hflush (T.support.min' hT_ne) (Finset.min'_mem _ hT_ne)).1

/-- **Tuple-Expansion Correctness of Algorithm 1**: On any list of nonempty Parikh vectors `Ps`,
`algoOpt Ps` is the concatenation of a valid duplicate-free grouped tuple ordering of `Ps`. -/
theorem algoOpt_isValidTupleExpansion (Ps : List (β →₀ ℕ))
    (hPs : ∀ P ∈ Ps, P.support.Nonempty) :
    IsValidTupleExpansion Ps (algoOpt Ps) := by
  have hinv := foldl_processParikh_inv Ps hPs
  unfold algoOpt
  rcases hinv with ⟨hPs_nil, _, _⟩ | ⟨hstk_nil, _, _, _, hexp⟩ |
    ⟨T, rest, hstk_eq, hsinv, _, hflush⟩
  · subst hPs_nil
    refine ⟨[], rfl, fun i hi ↦ (by simp at hi), ?_⟩
    simp [finishOptBWT]
  · simp [finishOptBWT, hstk_nil, hexp]
  · have hT_ne : T.support.Nonempty := stackInv_head_nonempty hsinv
    simp only [finishOptBWT, hstk_eq, hT_ne, ↓reduceDIte]
    exact (hflush (T.support.min' hT_ne) (Finset.min'_mem _ hT_ne)).2

/-- **Global Optimality of Algorithm 1 on Arbitrary Block Permutations**: For any list of nonempty
blocks `Us` whose Parikh vectors are `Ps`, `algoOpt Ps` has at most as many runs as `Us.flatten`. -/
theorem algoOpt_le_numRuns {Us : List (List β)} {Ps : List (β →₀ ℕ)}
    (hUs : ∀ u ∈ Us, u ≠ []) (hpar : Us.map parikhVec = Ps) :
    numRuns (algoOpt Ps) ≤ numRuns Us.flatten := by
  have hPs : ∀ P ∈ Ps, P.support.Nonempty := by
    intro P hP
    rw [← hpar] at hP
    rcases List.mem_map.mp hP with ⟨u, hu, rfl⟩
    have hne : u ≠ [] := hUs u hu
    cases u with
    | nil => exact absurd rfl hne
    | cons a _ => exact ⟨a, by simp⟩
  have heq := algoOpt_numRuns_add_optMatches Ps hPs
  have hlb := dp_numRuns_lower_bound hUs hpar
  omega

end Algorithm1

section MainOptBWTTheorems

variable {α : Type*} [LinearOrder α]

private theorem destutter'_ne_nodup_of_pairwise_le {γ : Type*} [LinearOrder γ]
    (a : γ) (tl : List γ) (hale : ∀ b ∈ tl, a ≤ b) (htl : tl.Pairwise (· ≤ ·)) :
    (List.destutter' (· ≠ ·) a tl).Nodup ∧
      ∀ y ∈ List.destutter' (· ≠ ·) a tl, a ≤ y := by
  induction tl generalizing a with
  | nil => simp [List.destutter']
  | cons b r ih =>
    have hab : a ≤ b := hale b List.mem_cons_self
    have hbr := List.pairwise_cons.mp htl
    by_cases heq : a = b
    · subst heq
      simpa [List.destutter'] using ih a hbr.1 hbr.2
    · have halt : a < b := lt_of_le_of_ne hab heq
      rcases ih b hbr.1 hbr.2 with ⟨hnd, hge⟩
      simp only [List.destutter', ne_eq, heq, not_false_eq_true, ↓reduceIte]
      refine ⟨List.nodup_cons.mpr ⟨fun ha_mem ↦ not_lt_of_ge (hge a ha_mem) halt, hnd⟩, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact le_rfl
      · exact le_trans hab (hge y hy')

private theorem distinctSuffixes_nodup {k : ℕ} (M : Fin k → List α) :
    (distinctSuffixes M).Nodup := by
  rw [distinctSuffixes_eq_destutter]
  have hsort : ((sortedSuffixList M).map (rawSuffix M)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (sortedSuffixList_pairwise_rawSuffix_le M)
  cases h : (sortedSuffixList M).map (rawSuffix M) with
  | nil => simp
  | cons a tl =>
    rw [h] at hsort
    have hpw := List.pairwise_cons.mp hsort
    change (List.destutter' (· ≠ ·) a tl).Nodup
    convert (destutter'_ne_nodup_of_pairwise_le a tl hpw.1 hpw.2).1

/-- **Headline Optimality Theorem (`arXiv:2212.01156`, Abstract & Section 3.1,
`main.tex:195-200, 243-244`)**: For every string collection `M : Fin k → List α` and every
permutation `π : Equiv.Perm (Fin k)` of the input collection, `optBWT M` has no more equal-letter
runs than `mdolBWT (M ∘ π)`. -/
theorem optBWT_optimal {k : ℕ} (M : Fin k → List α) (π : Equiv.Perm (Fin k)) :
    numRuns (optBWT M) ≤ numRuns (mdolBWT (M ∘ π)) := by
  rw [← sapIntervals_flatten (M ∘ π)]
  exact algoOpt_le_numRuns (sapIntervals_ne_nil (M ∘ π)) (sapIntervals_comp_perm_parikhVec M π)

/-- **Headline Realizability Theorem (`arXiv:2212.01156`, Abstract & Section 1,
`main.tex:197, 243-244`)**: For every string collection `M : Fin k → List α`, there exists an
explicit input-collection permutation `π : Equiv.Perm (Fin k)` whose multidollar BWT equals
`optBWT M`. -/
theorem optBWT_realizable {k : ℕ} (M : Fin k → List α) :
    ∃ π : Equiv.Perm (Fin k), mdolBWT (M ∘ π) = optBWT M := by
  let ds := distinctSuffixes M
  let Ps := (sapIntervals M).map parikhVec
  have hPs_ne : ∀ P ∈ Ps, P.support.Nonempty := by
    intro P hP
    rcases List.mem_map.mp hP with ⟨I, hI, rfl⟩
    have hne := sapIntervals_ne_nil M I hI
    cases I with
    | nil => exact absurd rfl hne
    | cons a _ => exact ⟨a, by simp⟩
  rcases algoOpt_isValidTupleExpansion Ps hPs_ne with ⟨ords, hlen, hvalid, hout⟩
  have hPs_len : Ps.length = ds.length := by
    simp [Ps, ds, sapIntervals_eq_map_sapIntervalOf]
  have hds_nd : ds.Nodup := distinctSuffixes_nodup M
  let ordFn : List α → List (WithBot α) := fun w ↦
    if hw : w ∈ ds then
      ords[ds.idxOf w]'(by rw [hlen, hPs_len]; exact List.idxOf_lt_length_of_mem hw)
    else []
  refine ⟨realizePerm M ordFn, ?_⟩
  have hord_valid : ∀ (i : ℕ) (hi : i < ds.length),
      ordFn (ds[i]'hi) = ords[i]'(by omega) := by
    intro i hi
    have hmem : ds[i]'hi ∈ ds := List.getElem_mem hi
    simp only [ordFn, hmem, ↓reduceDIte, List.Nodup.idxOf_getElem hds_nd i hi]
  have hnd_all : ∀ w ∈ ds, (ordFn w).Nodup := by
    intro w hw
    have hi : ds.idxOf w < ds.length := List.idxOf_lt_length_of_mem hw
    have hget : ds[ds.idxOf w]'hi = w := List.getElem_idxOf hi
    have hval := hvalid (ds.idxOf w) (by omega)
    rw [← hget, hord_valid (ds.idxOf w) hi]
    exact hval.1
  have hsupp_all : ∀ w ∈ ds, (ordFn w).toFinset = (sapIntervalOf M w).toFinset := by
    intro w hw
    have hi : ds.idxOf w < ds.length := List.idxOf_lt_length_of_mem hw
    have hget : ds[ds.idxOf w]'hi = w := List.getElem_idxOf hi
    have hval := hvalid (ds.idxOf w) (by omega)
    rw [← hget, hord_valid (ds.idxOf w) hi]
    have hPs_get : Ps[ds.idxOf w]'(by omega) = parikhVec (sapIntervalOf M (ds[ds.idxOf w]'hi)) := by
      simp [Ps, sapIntervals_eq_map_sapIntervalOf, ds]
    simpa [hPs_get] using hval.2
  rw [realizePerm_mdolBWT M ordFn hnd_all hsupp_all]
  change _ = algoOpt Ps
  rw [hout]
  congr 1
  apply List.ext_getElem
  · simp [ds, hlen, hPs_len]
  · intro i hi₁ hi₂
    have hi : i < ds.length := by simpa [ds] using hi₁
    have hPs_get : Ps[i]'(by omega) = parikhVec (sapIntervalOf M (ds[i]'hi)) := by
      simp [Ps, sapIntervals_eq_map_sapIntervalOf, ds]
    have hord_i : ordFn (ds[i]'hi) = ords[i]'(by omega) := hord_valid i hi
    simp only [List.getElem_map, List.getElem_zipWith]
    rw [hPs_get, hord_i]

end MainOptBWTTheorems

section ReducedSapEquivalence

variable {β : Type*} [LinearOrder β]

private theorem processParikh_single_replicate (st : OptBWTState β) (c : β) (n : ℕ) :
    (List.replicate (n + 1) (Finsupp.single c 1)).foldl processParikh st =
      processParikh st (Finsupp.single c (n + 1)) := by
  have hsupp_of_pos : ∀ k : ℕ, 0 < k → (Finsupp.single c k : β →₀ ℕ).support = {c} := by
    intro k hk
    ext x
    simp only [Finsupp.mem_support_iff, Finsupp.single_apply, Finset.mem_singleton]
    by_cases hcx : c = x
    · subst hcx; simp [Nat.ne_of_gt hk]
    · simp [hcx, Ne.symm hcx]
  have hstep_of_pos : ∀ (st₀ : OptBWTState β) (k : ℕ) (hk : 0 < k),
      processParikh st₀ (Finsupp.single c k) =
        ⟨(match st₀.stack with
          | [] => st₀.output
          | T :: rest =>
            if hI : (T.support ∩ {c}).Nonempty then
              st₀.output ++ flushStackBWT (T :: rest) c
            else if hT : T.support.Nonempty then
              st₀.output ++ flushStackBWT (T :: rest) (T.support.min' hT)
            else st₀.output) ++ List.replicate k c, []⟩ := by
    intro st₀ k hk
    have hsupp : (Finsupp.single c k : β →₀ ℕ).support = {c} := hsupp_of_pos k hk
    have hval : (Finsupp.single c k : β →₀ ℕ) c = k := Finsupp.single_eq_same
    rcases st₀ with ⟨out, stk⟩
    cases stk with
    | nil =>
      unfold processParikh
      simp only [hsupp, Finset.card_singleton, le_refl, ↓reduceIte, Finset.singleton_nonempty,
        ↓reduceDIte, Finset.min'_singleton, hval]
    | cons T rest =>
      have hcard_le : (T.support ∩ {c}).card ≤ 1 := by
        calc
          (T.support ∩ {c}).card ≤ ({c} : Finset β).card :=
            Finset.card_le_card Finset.inter_subset_right
          _ = 1 := Finset.card_singleton c
      have hnot2 : ¬ 2 ≤ (T.support ∩ {c}).card := by omega
      unfold processParikh
      dsimp only
      rw [hsupp]
      simp only [hnot2, ↓reduceIte]
      by_cases hI : (T.support ∩ {c}).Nonempty
      · have hmin : (T.support ∩ {c}).min' hI = c := by
          have hmem := Finset.min'_mem _ hI
          exact Finset.mem_singleton.mp (Finset.mem_inter.mp hmem).2
        have herase : ¬ (parikhErase (Finsupp.single c k : β →₀ ℕ) c).support.Nonempty := by
          rw [parikhErase_support, hsupp, Finset.erase_singleton]
          exact Finset.not_nonempty_empty
        simp only [hI, ↓reduceDIte, hmin, herase, ↓reduceIte, hval]
      · simp only [hI, ↓reduceDIte, Finset.card_singleton, le_refl, ↓reduceIte,
          Finset.singleton_nonempty, Finset.min'_singleton, hval]
  have hfold_empty : ∀ (out : List β) (m : ℕ),
      (List.replicate m (Finsupp.single c 1)).foldl processParikh ⟨out, []⟩ =
        ⟨out ++ List.replicate m c, []⟩ := by
    intro out m
    induction m generalizing out with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.foldl_cons, hstep_of_pos ⟨out, []⟩ 1 Nat.one_pos]
      dsimp only
      rw [ih, List.append_assoc, List.replicate_one, List.singleton_append, List.replicate_succ]
  rw [List.replicate_succ, List.foldl_cons, hstep_of_pos st 1 Nat.one_pos,
    hstep_of_pos st (n + 1) (Nat.succ_pos n), hfold_empty, List.append_assoc, List.replicate_one,
    List.singleton_append, List.replicate_succ]

private theorem foldl_reduced_eq_foldl (Gs : List (List β)) (hne : ∀ I ∈ Gs, I ≠ [])
    (st : OptBWTState β) :
    ((Gs.flatMap fun I ↦ if I.toFinset.card ≤ 1 then I.map (fun c ↦ [c]) else [I]).map
        parikhVec).foldl processParikh st =
      (Gs.map parikhVec).foldl processParikh st := by
  induction Gs generalizing st with
  | nil => rfl
  | cons I Gs ih =>
    have hI : I ≠ [] := hne I List.mem_cons_self
    have hGs : ∀ J ∈ Gs, J ≠ [] := fun J hJ ↦ hne J (List.mem_cons_of_mem I hJ)
    simp only [List.flatMap_cons, List.map_append, List.foldl_append, List.map_cons,
      List.foldl_cons]
    by_cases hc : I.toFinset.card ≤ 1
    · simp only [hc, ↓reduceIte]
      cases I with
      | nil => exact absurd rfl hI
      | cons a tl =>
        have hall : ∀ x ∈ a :: tl, x = a := by
          intro x hx
          exact Finset.card_le_one.mp hc x (List.mem_toFinset.mpr hx)
            a (List.mem_toFinset.mpr List.mem_cons_self)
        have hrep : a :: tl = List.replicate (tl.length + 1) a := by
          apply List.ext_getElem
          · simp
          · intro i hi _
            simp [hall _ (List.getElem_mem hi)]
        have hmap_sing : ((a :: tl).map (fun c ↦ [c])).map parikhVec =
            List.replicate (tl.length + 1) (Finsupp.single a 1) := by
          rw [hrep]
          simp [List.map_replicate]
        have hpar_I : parikhVec (a :: tl) = Finsupp.single a (tl.length + 1) := by
          rw [hrep, parikhVec_replicate]
        rw [hmap_sing, hpar_I, processParikh_single_replicate]
        exact ih hGs _
    · simp only [hc, ↓reduceIte, List.map_singleton, List.foldl_cons, List.foldl_nil]
      exact ih hGs _

/-- **SAP vs. Reduced-SAP Equivalence (`Section 3`, `main.tex:348-351`)**: Running Algorithm 1
on the intervals of the reduced SAP-array yields the exact same optimal BWT as running Algorithm 1
on the full SAP-array. -/
theorem optBWT_of_reducedSap_eq_optBWT {α : Type*} [LinearOrder α] {k : ℕ}
    (M : Fin k → List α) :
    optBWTFromReducedSap M = optBWT M := by
  unfold optBWTFromReducedSap optBWT algoOpt
  rw [reducedSapIntervals_eq_flatMap M,
    foldl_reduced_eq_foldl (sapIntervals M) (sapIntervals_ne_nil M)]

end ReducedSapEquivalence

end Papers.arxiv_2212_01156
