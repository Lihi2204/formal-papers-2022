module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans de Nivelle, Dina Muktubayeva,
   "Generating Tokenizers with Flat Automata", arXiv:2209.10313,
   https://arxiv.org/abs/2209.10313, DOI: https://doi.org/10.4204/EPTCS.370.5. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10313.Hopcroft

/-!
# Quotient Classifiers and State Minimization

This module formalizes sorted quotient classifiers `C / P` and Myhill–Nerode minimization of
deterministic flat classifiers from Section 7 (`State Minimization`) of Hans de Nivelle and Dina
Muktubayeva, *Generating Tokenizers with Flat Automata* (`arXiv:2209.10313`, GandALF 2022).

## Main definitions

* `Classifier.StatePartition.blockMin`: minimal state element of each partition block.
* `Classifier.StatePartition.sortByMin`: block ordering by minimal element ensuring `1 ∈ P_1`
  (0-based: `0 ∈ P_0`).
* `Classifier.quotient`: quotient deterministic classifier `C / P`.
* `Classifier.minimize`: minimal deterministic classifier obtained by running Hopcroft's algorithm
  from `f(r) = t_r` and taking the sorted quotient.
* `Classifier.AllStatesReachable`: reachability of all states from `C.start`.

## Main results

* `Classifier.classify_quotient`, `Classifier.classify_minimize`: quotienting by a congruence
  partition (and in particular `minimize`) preserves determinism, well-formedness, and word
  classification on all words.
* `Classifier.minimize_reduced`: distinct states of `C.minimize` are behaviorally inequivalent.
* `Classifier.minimize_size_le_of_congruence`, `Classifier.minimize_size_le_of_reachable`:
  minimality of `C.minimize` in state count over all congruences and over all behaviorally
  equivalent deterministic classifiers when `C` is reachable.
-/

namespace Papers.arxiv_2209_10313

namespace Classifier

public section

universe u v

variable {α : Type u} [LinearOrder α] [WellFoundedLT α] [Nonempty α] {T : Type v}

section QuotientClassifier

namespace StatePartition

/-- The minimum state of block `k`. -/
def blockMin {C : Classifier α T} (P : StatePartition C) (k : Fin P.blocks.length) :
    Fin C.size :=
  P.blocks[k.val].min' (P.nonempty_blocks _ (List.getElem_mem k.isLt))

theorem blockMin_mem {C : Classifier α T} (P : StatePartition C) (k : Fin P.blocks.length) :
    P.blockMin k ∈ P.blocks[k.val] :=
  Finset.min'_mem _ _

theorem blockMin_le {C : Classifier α T} (P : StatePartition C) (k : Fin P.blocks.length)
    {q : Fin C.size} (hq : q ∈ P.blocks[k.val]) : P.blockMin k ≤ q :=
  Finset.min'_le _ q hq

theorem blockMin_injective {C : Classifier α T} (P : StatePartition C) :
    Function.Injective P.blockMin := by
  intro i j hij
  exact P.eq_of_mem_blocks (P.blockMin_mem i) (hij ▸ P.blockMin_mem j)

private def minSet {C : Classifier α T} (P : StatePartition C) : Finset (Fin C.size) :=
  Finset.univ.image P.blockMin

private theorem start_mem_minSet {C : Classifier α T} (P : StatePartition C) :
    C.start ∈ P.minSet := by
  rw [minSet, Finset.mem_image]
  refine ⟨P.indexOf C.start, Finset.mem_univ _, ?_⟩
  apply le_antisymm
  · exact P.blockMin_le (P.indexOf C.start) (P.mem_blocks_indexOf C.start)
  · exact Fin.mk_le_mk.2 (by rw [start_val]; exact Nat.zero_le _)

private theorem blocks_indexOf_blockMin {C : Classifier α T} (P : StatePartition C)
    (k : Fin P.blocks.length) :
    P.blocks[(P.indexOf (P.blockMin k)).val] = P.blocks[k.val] := by
  have hk : P.indexOf (P.blockMin k) = k := (P.indexOf_eq_iff _ k).2 (P.blockMin_mem k)
  simp [hk]

/-- Sort the blocks of `P` in increasing order of their minimal element (`Sect_minimization`),
guaranteeing `0 ∈ (P.sortByMin).blocks[0]`. -/
noncomputable def sortByMin {C : Classifier α T} (P : StatePartition C) : StatePartition C where
  blocks := (P.minSet.sort (· ≤ ·)).map fun m ↦ P.blocks[(P.indexOf m).val]
  nonempty_blocks B hB := by
    obtain ⟨m, _, rfl⟩ := List.mem_map.1 hB
    exact P.nonempty_blocks _ (List.getElem_mem _)
  pairwise_disjoint := by
    have hnodup : (P.minSet.sort (· ≤ ·)).Nodup := P.minSet.sort_nodup (· ≤ ·)
    rw [List.pairwise_map]
    refine hnodup.imp_of_mem ?_
    intro m₁ m₂ hm₁ hm₂ hne
    rw [Finset.mem_sort] at hm₁ hm₂
    rw [minSet, Finset.mem_image] at hm₁ hm₂
    obtain ⟨k₁, _, rfl⟩ := hm₁
    obtain ⟨k₂, _, rfl⟩ := hm₂
    rw [P.blocks_indexOf_blockMin k₁, P.blocks_indexOf_blockMin k₂]
    exact P.disjoint_blocks k₁.isLt k₂.isLt (fun h ↦ hne (congrArg P.blockMin (Fin.ext h)))
  cover q := by
    set k := P.indexOf q
    have hm : P.blockMin k ∈ P.minSet.sort (· ≤ ·) := by
      rw [Finset.mem_sort, minSet, Finset.mem_image]
      exact ⟨k, Finset.mem_univ _, rfl⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hm
    refine ⟨⟨idx, by rw [List.length_map]; exact hidx⟩, ?_⟩
    rw [List.getElem_map, hget, P.blocks_indexOf_blockMin k]
    exact P.mem_blocks_indexOf q

/-- Sorting preserves the number of blocks. -/
theorem sortByMin_blocks_length {C : Classifier α T} (P : StatePartition C) :
    P.sortByMin.blocks.length = P.blocks.length := by
  simp only [sortByMin, List.length_map, Finset.length_sort, minSet]
  rw [Finset.card_image_of_injective _ P.blockMin_injective, Finset.card_univ, Fintype.card_fin]

/-- Sorting preserves the equivalence relation `SameBlock`. -/
theorem sameBlock_sortByMin_iff {C : Classifier α T} (P : StatePartition C) (i j : Fin C.size) :
    P.sortByMin.SameBlock i j ↔ P.SameBlock i j := by
  rw [sameBlock_iff_indexOf_eq, sameBlock_iff_indexOf_eq]
  constructor
  · intro heq
    set k := P.sortByMin.indexOf i
    have hi : i ∈ P.sortByMin.blocks[k.val] := P.sortByMin.mem_blocks_indexOf i
    have hj : j ∈ P.sortByMin.blocks[k.val] := by
      simp only [heq]
      exact P.sortByMin.mem_blocks_indexOf j
    have hklen : k.val < ((P.minSet.sort (· ≤ ·)).map fun m ↦ P.blocks[(P.indexOf m).val]).length :=
      k.isLt
    change i ∈ ((P.minSet.sort (· ≤ ·)).map fun m ↦ P.blocks[(P.indexOf m).val])[k.val]'hklen at hi
    change j ∈ ((P.minSet.sort (· ≤ ·)).map fun m ↦ P.blocks[(P.indexOf m).val])[k.val]'hklen at hj
    rw [List.getElem_map] at hi hj
    rw [(P.indexOf_eq_iff i _).2 hi, (P.indexOf_eq_iff j _).2 hj]
  · intro heq
    set k := P.indexOf i
    have hi : i ∈ P.blocks[k.val] := P.mem_blocks_indexOf i
    have hj : j ∈ P.blocks[k.val] := by
      simp only [heq]
      exact P.mem_blocks_indexOf j
    have hm : P.blockMin k ∈ P.minSet.sort (· ≤ ·) := by
      rw [Finset.mem_sort, minSet, Finset.mem_image]
      exact ⟨k, Finset.mem_univ _, rfl⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hm
    have hidx_map :
        idx < ((P.minSet.sort (· ≤ ·)).map fun m ↦ P.blocks[(P.indexOf m).val]).length := by
      rw [List.length_map]; exact hidx
    have hi' : i ∈ P.sortByMin.blocks[idx]'hidx_map := by
      change i ∈ ((P.minSet.sort (· ≤ ·)).map fun m ↦ P.blocks[(P.indexOf m).val])[idx]'hidx_map
      rw [List.getElem_map, hget, P.blocks_indexOf_blockMin k]
      exact hi
    have hj' : j ∈ P.sortByMin.blocks[idx]'hidx_map := by
      change j ∈ ((P.minSet.sort (· ≤ ·)).map fun m ↦ P.blocks[(P.indexOf m).val])[idx]'hidx_map
      rw [List.getElem_map, hget, P.blocks_indexOf_blockMin k]
      exact hj
    rw [(P.sortByMin.indexOf_eq_iff i ⟨idx, hidx_map⟩).2 hi',
      (P.sortByMin.indexOf_eq_iff j ⟨idx, hidx_map⟩).2 hj']

/-- After sorting by minimal element, the initial/error state `0` lies in block `0` (`1 ∈ P_1`). -/
theorem start_mem_sortByMin_zero {C : Classifier α T} (P : StatePartition C) :
    C.start ∈ P.sortByMin.blocks[0]'(P.sortByMin.blocks_length_pos) := by
  have hlen : 0 < (P.minSet.sort (· ≤ ·)).length := by
    have := P.sortByMin.blocks_length_pos
    simpa [sortByMin] using this
  have hsorted : (P.minSet.sort (· ≤ ·)).Pairwise (· ≤ ·) := P.minSet.pairwise_sort (· ≤ ·)
  have h0_mem : C.start ∈ P.minSet.sort (· ≤ ·) :=
    (Finset.mem_sort (· ≤ ·)).2 P.start_mem_minSet
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 h0_mem
  have hhead : (P.minSet.sort (· ≤ ·))[0]'hlen = C.start := by
    by_cases hidx0 : idx = 0
    · subst hidx0; exact hget
    · have hle1 : (P.minSet.sort (· ≤ ·))[0]'hlen ≤ (P.minSet.sort (· ≤ ·))[idx]'hidx :=
        List.pairwise_iff_getElem.1 hsorted 0 idx hlen hidx (Nat.pos_of_ne_zero hidx0)
      rw [hget] at hle1
      exact le_antisymm hle1 (Fin.mk_le_mk.2 (by rw [start_val]; exact Nat.zero_le _))
  have h0len : 0 < ((P.minSet.sort (· ≤ ·)).map fun m ↦ P.blocks[(P.indexOf m).val]).length := by
    rw [List.length_map]; exact hlen
  change C.start ∈
    ((P.minSet.sort (· ≤ ·)).map fun m ↦ P.blocks[(P.indexOf m).val])[0]'h0len
  rw [List.getElem_map, hhead]
  exact P.mem_blocks_indexOf C.start

/-- `blockMin` of block `0` in `P.sortByMin` is `C.start`. -/
theorem blockMin_sortByMin_zero {C : Classifier α T} (P : StatePartition C) :
    P.sortByMin.blockMin ⟨0, P.sortByMin.blocks_length_pos⟩ = C.start := by
  apply le_antisymm
  · exact P.sortByMin.blockMin_le ⟨0, P.sortByMin.blocks_length_pos⟩ P.start_mem_sortByMin_zero
  · exact Fin.mk_le_mk.2 (by rw [start_val]; exact Nat.zero_le _)

end StatePartition

/-- State `k` of the sorted quotient classifier `C / P`. -/
private noncomputable def quotientState (C : Classifier α T) (P : StatePartition C)
    (k : Fin P.sortByMin.blocks.length) : ClassifierState α T :=
  let Q := P.sortByMin
  let r := Q.blockMin k
  let φ : BorderFunc α (Option ℤ) :=
    C.states[r.val].trans.map fun opt ↦
      opt.map fun d ↦
        if h : 0 ≤ (r.val : ℤ) + d ∧ (r.val : ℤ) + d < (C.size : ℤ) then
          ((Q.indexOf ⟨((r.val : ℤ) + d).toNat, by omega⟩).val : ℤ) - (k.val : ℤ)
        else
          0
  { eps := ∅, trans := φ, token := C.token r }

/-- The quotient deterministic classifier `C / P` obtained by sorting the blocks of `P` by their
minimal element (so `0 ∈ P_0`), choosing the minimum state `r_k` of each block as representative,
and redirecting transitions via `I` (`Sect_minimization`). -/
noncomputable def quotient (C : Classifier α T) (P : StatePartition C) : Classifier α T where
  states := List.ofFn (quotientState C P)
  nonempty := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_ofFn, List.length_nil] at hlen
    have := P.sortByMin.blocks_length_pos
    omega
  eps_valid i hi j hj := by
    rw [List.getElem_ofFn] at hj
    exact absurd hj (Finset.notMem_empty j)
  trans_valid i hi σ _ j hfun := by
    rw [List.getElem_ofFn] at hfun
    have hev := BorderFunc.eval_eq_of_toFun_eq_some hfun
    dsimp only [quotientState] at hev
    rw [BorderFunc.eval_map] at hev
    set r := P.sortByMin.blockMin ⟨i, by simpa using hi⟩
    cases horig : C.states[r.val].trans.eval σ with
    | none =>
      rw [horig, Option.map_none] at hev
      exact nomatch hev
    | some d =>
      rw [horig, Option.map_some] at hev
      have hbd := C.trans_eval_valid r.isLt σ horig
      simp only [Option.some.injEq] at hev
      split_ifs at hev with hcond
      · subst hev
        simp only [List.length_ofFn]
        omega
      · exact absurd hbd hcond

/-- The size of `C.quotient P` equals the number of blocks of `P`. -/
theorem size_quotient (C : Classifier α T) (P : StatePartition C) :
    (C.quotient P).size = P.blocks.length := by
  change (List.ofFn (quotientState C P)).length = P.blocks.length
  rw [List.length_ofFn, P.sortByMin_blocks_length]

/-- Every quotient classifier is deterministic (zero `ε`-transitions). -/
theorem isDeterministic_quotient (C : Classifier α T) (P : StatePartition C) :
    (C.quotient P).IsDeterministic := by
  rw [isDeterministic_iff]
  intro i hi
  have hi' : i < (List.ofFn (quotientState C P)).length := hi
  change ((List.ofFn (quotientState C P))[i]'hi').eps = ∅
  rw [List.getElem_ofFn]
  rfl

private theorem token_quotient_eq (C : Classifier α T) (P : StatePartition C)
    (k : Fin (C.quotient P).size) :
    (C.quotient P).token k =
      C.token (P.sortByMin.blockMin ⟨k.val, by
        have h1 := k.isLt
        have h2 := size_quotient C P
        have h3 := P.sortByMin_blocks_length
        omega⟩) := by
  rw [token_eq]
  have hk' : k.val < (List.ofFn (quotientState C P)).length := k.isLt
  change ((List.ofFn (quotientState C P))[k.val]'hk').token = _
  rw [List.getElem_ofFn]
  rfl

/-- Quotienting preserves the error token `t_1` (`1 ∈ P_1`). -/
theorem errorToken_quotient (C : Classifier α T) (P : StatePartition C) :
    (C.quotient P).errorToken = C.errorToken := by
  rw [errorToken_eq, errorToken_eq, token_quotient_eq]
  have h0 : (⟨(C.quotient P).start.val, by
      have h1 := (C.quotient P).start.isLt
      have h2 := size_quotient C P
      have h3 := P.sortByMin_blocks_length
      omega⟩ : Fin P.sortByMin.blocks.length) =
      ⟨0, P.sortByMin.blocks_length_pos⟩ := by
    ext; exact start_val _
  rw [h0, P.blockMin_sortByMin_zero]

/-- Quotient index map `I : Fin C.size → Fin (C.quotient P).size`. -/
private noncomputable def quotIndex (C : Classifier α T) (P : StatePartition C)
    (q : Fin C.size) : Fin (C.quotient P).size :=
  ⟨(P.sortByMin.indexOf q).val, by
    have h1 := (P.sortByMin.indexOf q).isLt
    have h2 := size_quotient C P
    have h3 := P.sortByMin_blocks_length
    omega⟩

private theorem quotIndex_start (C : Classifier α T) (P : StatePartition C) :
    quotIndex C P C.start = (C.quotient P).start := by
  ext
  rw [start_val]
  dsimp only [quotIndex]
  have h0 : P.sortByMin.indexOf C.start = ⟨0, P.sortByMin.blocks_length_pos⟩ :=
    (P.sortByMin.indexOf_eq_iff C.start _).2 P.start_mem_sortByMin_zero
  rw [h0]

private theorem token_quotIndex_of_isCongruence (C : Classifier α T) {P : StatePartition C}
    (hcong : P.IsCongruence) (q : Fin C.size) :
    (C.quotient P).token (quotIndex C P q) = C.token q := by
  rw [token_quotient_eq]
  apply (StatePartition.isCongruence_iff.1 hcong).1
  rw [← P.sameBlock_sortByMin_iff, StatePartition.sameBlock_iff_indexOf_eq]
  exact (P.sortByMin.indexOf_eq_iff _ _).2 (P.sortByMin.blockMin_mem _)

private theorem stepDet_quotient_of_isCongruence (C : Classifier α T) {P : StatePartition C}
    (hcong : P.IsCongruence) (q : Fin C.size) (σ : α) :
    (C.quotient P).stepDet (quotIndex C P q) σ = (C.stepDet q σ).map (quotIndex C P) := by
  set Q := P.sortByMin
  set k := Q.indexOf q
  set r := Q.blockMin k
  have hsame_rq : P.SameBlock r q := by
    rw [← P.sameBlock_sortByMin_iff, StatePartition.sameBlock_iff_indexOf_eq]
    exact (Q.indexOf_eq_iff r k).2 (Q.blockMin_mem k)
  have hrel := (StatePartition.isCongruence_iff.1 hcong).2 r q hsame_rq σ
  have hk_len : k.val < (List.ofFn (quotientState C P)).length := by
    rw [List.length_ofFn]; exact k.isLt
  have hstep_r : ∀ target : Fin (C.quotient P).size,
      (C.quotient P).stepDet (quotIndex C P q) σ = some target ↔
        ∃ q' : Fin C.size, C.stepDet r σ = some q' ∧ quotIndex C P q' = target := by
    intro target
    rw [stepDet_eq_some_iff]
    constructor
    · rintro ⟨d, hd, hsum⟩
      change ((List.ofFn (quotientState C P))[k.val]'hk_len).trans.eval σ = some d at hd
      rw [List.getElem_ofFn] at hd
      dsimp only [quotientState] at hd
      rw [BorderFunc.eval_map] at hd
      cases horig : C.states[r.val].trans.eval σ with
      | none => rw [horig, Option.map_none] at hd; exact nomatch hd
      | some d₀ =>
        rw [horig, Option.map_some] at hd
        have hbd := C.trans_eval_valid r.isLt σ horig
        simp only [Option.some.injEq] at hd
        split_ifs at hd with hcond
        · subst hd
          set q' : Fin C.size := ⟨((r.val : ℤ) + d₀).toNat, by omega⟩
          refine ⟨q', (stepDet_eq_some_iff C r q' σ).2 ⟨d₀, horig, by simp [q']; omega⟩, ?_⟩
          ext
          dsimp only [quotIndex, Q, k] at hsum ⊢
          omega
        · exact absurd hbd hcond
    · rintro ⟨q', hstep, rfl⟩
      obtain ⟨d₀, hd₀, hsum₀⟩ := (stepDet_eq_some_iff C r q' σ).1 hstep
      have hbd := C.trans_eval_valid r.isLt σ hd₀
      refine ⟨((Q.indexOf q').val : ℤ) - (k.val : ℤ), ?_, by dsimp only [quotIndex, Q, k]; omega⟩
      change ((List.ofFn (quotientState C P))[k.val]'hk_len).trans.eval σ = _
      rw [List.getElem_ofFn]
      dsimp only [quotientState]
      rw [BorderFunc.eval_map, hd₀, Option.map_some]
      simp only [Option.some.injEq]
      split_ifs with hcond
      · congr 1
        have hq'_eq : (⟨((r.val : ℤ) + d₀).toNat, by omega⟩ : Fin C.size) = q' := by
          ext; dsimp only; omega
        exact congrArg (fun x : Fin C.size ↦ ((Q.indexOf x).val : ℤ)) hq'_eq
      · exact absurd hbd hcond
  cases hr_step : C.stepDet r σ <;> cases hq_step : C.stepDet q σ <;>
    simp only [hr_step, hq_step] at hrel
  · cases hQ : (C.quotient P).stepDet (quotIndex C P q) σ with
    | none => rfl
    | some target =>
      obtain ⟨q', hstep', _⟩ := (hstep_r target).1 hQ
      rw [hr_step] at hstep'
      simp at hstep'
  · exact nomatch hrel
  · exact nomatch hrel
  · rename_i r' q'
    cases hrel with
    | some hsame_next =>
      rw [Option.map_some]
      have hidx_eq : quotIndex C P r' = quotIndex C P q' := by
        ext
        dsimp only [quotIndex]
        exact congrArg Fin.val
          ((Q.sameBlock_iff_indexOf_eq r' q').1 ((P.sameBlock_sortByMin_iff r' q').2 hsame_next))
      rw [← hidx_eq]
      exact (hstep_r _).2 ⟨r', hr_step, rfl⟩

/-- Deterministic runs of `C / P` track deterministic runs of `C` via `quotIndex`. -/
private theorem runDet_quotient_of_isCongruence (C : Classifier α T) {P : StatePartition C}
    (hcong : P.IsCongruence) (q : Fin C.size) (w : List α) :
    (C.quotient P).runDet (quotIndex C P q) w = (C.runDet q w).map (quotIndex C P) := by
  induction w generalizing q with
  | nil => rw [runDet_nil, runDet_nil, Option.map_some]
  | cons σ u ih =>
    rw [runDet_cons, runDet_cons, stepDet_quotient_of_isCongruence C hcong q σ]
    cases C.stepDet q σ with
    | none => rfl
    | some q' =>
      simp only [Option.map_some, Option.bind_some]
      exact ih q'

/-- For every congruence partition `P`, `C / P` produces the exact same optional token stream from
`start` as `C`. -/
theorem runDet_token_quotient_of_isCongruence (C : Classifier α T) {P : StatePartition C}
    (hcong : P.IsCongruence) (w : List α) :
    ((C.quotient P).runDet (C.quotient P).start w).map (C.quotient P).token =
      (C.runDet C.start w).map C.token := by
  rw [← quotIndex_start C P, runDet_quotient_of_isCongruence C hcong C.start w, Option.map_map]
  cases C.runDet C.start w with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Function.comp_apply]
    exact congrArg some (token_quotIndex_of_isCongruence C hcong q)

/-- Every quotient classifier is well-formed (since it is deterministic). -/
theorem wellFormed_quotient (C : Classifier α T) (P : StatePartition C) :
    (C.quotient P).WellFormed :=
  wellFormed_of_isDeterministic (isDeterministic_quotient C P)

/-- Correctness of quotienting: for any deterministic classifier `C` and any congruence partition
`P`, `C / P` classifies every word identically to `C`. -/
theorem classify_quotient {C : Classifier α T} (hdet : C.IsDeterministic) {P : StatePartition C}
    (hcong : P.IsCongruence) (w : List α) :
    (C.quotient P).classify w = C.classify w := by
  have hdetQ : (C.quotient P).IsDeterministic := isDeterministic_quotient C P
  have herr : (C.quotient P).errorToken = C.errorToken := errorToken_quotient C P
  have hreach_tok : ∀ u : List α, ∀ t : T,
      (∃ j : Fin (C.quotient P).size, (C.quotient P).Reaches j u ∧ (C.quotient P).token j = t) ↔
      (∃ i : Fin C.size, C.Reaches i u ∧ C.token i = t) := by
    intro u t
    have hrun := runDet_token_quotient_of_isCongruence C hcong u
    constructor
    · rintro ⟨j, hj, htj⟩
      rw [reaches_iff_runDet_of_isDeterministic hdetQ] at hj
      rw [hj, Option.map_some, htj] at hrun
      cases hC : C.runDet C.start u with
      | none => rw [hC] at hrun; simp at hrun
      | some i =>
        rw [hC, Option.map_some] at hrun
        exact ⟨i, (reaches_iff_runDet_of_isDeterministic hdet i u).2 hC,
          (Option.some_injective _ hrun).symm⟩
    · rintro ⟨i, hi, hti⟩
      rw [reaches_iff_runDet_of_isDeterministic hdet] at hi
      rw [hi, Option.map_some, hti] at hrun
      cases hQ : (C.quotient P).runDet (C.quotient P).start u with
      | none => rw [hQ] at hrun; simp at hrun
      | some j =>
        rw [hQ, Option.map_some] at hrun
        exact ⟨j, (reaches_iff_runDet_of_isDeterministic hdetQ j u).2 hQ,
          Option.some_injective _ hrun⟩
  have hnonErr : ∀ u : List α,
      (∃ j : Fin (C.quotient P).size,
        (C.quotient P).Reaches j u ∧ (C.quotient P).token j ≠ (C.quotient P).errorToken) ↔
      (∃ i : Fin C.size, C.Reaches i u ∧ C.token i ≠ C.errorToken) := by
    intro u
    constructor
    · rintro ⟨j, hj, hne⟩
      obtain ⟨i, hi, hti⟩ := (hreach_tok u ((C.quotient P).token j)).1 ⟨j, hj, rfl⟩
      exact ⟨i, hi, by rw [hti, ← herr]; exact hne⟩
    · rintro ⟨i, hi, hne⟩
      obtain ⟨j, hj, htj⟩ := (hreach_tok u (C.token i)).2 ⟨i, hi, rfl⟩
      exact ⟨j, hj, by rw [htj, herr]; exact hne⟩
  rw [← classifies_iff_classify_eq, classifies_iff]
  rcases classifies_iff.1 (C.classify_spec w) with
      ⟨hnone, hw', ht'⟩ | ⟨hp, hmax, i, hri, hnei, _, ht'⟩
  · left
    refine ⟨?_, hw', by rw [herr]; exact ht'⟩
    intro u hu j hj
    by_contra hjne
    obtain ⟨i, hri, hnei⟩ := (hnonErr u).1 ⟨j, hj, hjne⟩
    exact hnei (hnone u hu i hri)
  · right
    obtain ⟨j, hrj, htj⟩ := (hreach_tok (C.classify w).1 (C.token i)).2 ⟨i, hri, rfl⟩
    refine ⟨hp, fun u hu hex ↦ hmax u hu ((hnonErr u).1 hex), j, hrj, ?_, ?_, ?_⟩
    · rw [htj, herr]; exact hnei
    · intro j' hrj' _
      rw [reaches_iff_runDet_of_isDeterministic hdetQ] at hrj hrj'
      exact le_of_eq (Option.some_injective _ (hrj'.symm.trans hrj))
    · rw [htj, ht']

end QuotientClassifier

section Minimization

/-- The minimized deterministic classifier obtained by running Hopcroft's algorithm with the
token-classification initialization strategy `f(r) = t_r` and taking the sorted quotient
(`Sect_minimization`). -/
noncomputable def minimize (C : Classifier α T) : Classifier α T :=
  C.quotient (C.hopcroftPartition C.token)

/-- The size of `C.minimize` equals the number of blocks in `C.hopcroftPartition C.token`. -/
theorem size_minimize (C : Classifier α T) :
    C.minimize.size = (C.hopcroftPartition C.token).blocks.length :=
  size_quotient C _

/-- `C.minimize` is deterministic. -/
theorem isDeterministic_minimize (C : Classifier α T) : C.minimize.IsDeterministic :=
  isDeterministic_quotient C _

/-- `C.minimize` is well-formed. -/
theorem wellFormed_minimize (C : Classifier α T) : C.minimize.WellFormed :=
  wellFormed_quotient C _

/-- Correctness of minimization: for any deterministic classifier `C`, `C.minimize` classifies
every word identically to `C`. -/
theorem classify_minimize {C : Classifier α T} (hdet : C.IsDeterministic) (w : List α) :
    C.minimize.classify w = C.classify w :=
  classify_quotient hdet
    (isCongruence_hopcroftPartition C C.token (fun _ _ h ↦ h) (fun _ _ h ↦ h.token_eq)) w

/-- Reducedness of `C.minimize`: distinct states of `C.minimize` are behaviorally inequivalent. -/
theorem minimize_reduced (C : Classifier α T) {x y : Fin C.minimize.size}
    (h : C.minimize.StateEquiv x y) : x = y := by
  set P := C.hopcroftPartition C.token
  have hcong : P.IsCongruence :=
    isCongruence_hopcroftPartition C C.token (fun _ _ h ↦ h) (fun _ _ h ↦ h.token_eq)
  set Q := P.sortByMin
  have hsz : C.minimize.size = P.blocks.length := size_quotient C P
  have hQlen : Q.blocks.length = P.blocks.length := P.sortByMin_blocks_length
  have hxlt : x.val < Q.blocks.length := by have := x.isLt; omega
  have hylt : y.val < Q.blocks.length := by have := y.isLt; omega
  set rx := Q.blockMin ⟨x.val, hxlt⟩
  set ry := Q.blockMin ⟨y.val, hylt⟩
  have hqx : quotIndex C P rx = x := by
    ext
    dsimp only [quotIndex]
    exact congrArg Fin.val ((Q.indexOf_eq_iff rx ⟨x.val, hxlt⟩).2 (Q.blockMin_mem _))
  have hqy : quotIndex C P ry = y := by
    ext
    dsimp only [quotIndex]
    exact congrArg Fin.val ((Q.indexOf_eq_iff ry ⟨y.val, hylt⟩).2 (Q.blockMin_mem _))
  have hrxry : C.StateEquiv rx ry := by
    rw [stateEquiv_iff]
    intro w
    have hxw := runDet_quotient_of_isCongruence C hcong rx w
    have hyw := runDet_quotient_of_isCongruence C hcong ry w
    have htx : ((C.quotient P).runDet x w).map (C.quotient P).token =
        (C.runDet rx w).map C.token := by
      rw [← hqx, hxw, Option.map_map]
      cases C.runDet rx w with
      | none => rfl
      | some q =>
        simp only [Option.map_some, Function.comp_apply]
        exact congrArg some (token_quotIndex_of_isCongruence C hcong q)
    have hty : ((C.quotient P).runDet y w).map (C.quotient P).token =
        (C.runDet ry w).map C.token := by
      rw [← hqy, hyw, Option.map_map]
      cases C.runDet ry w with
      | none => rfl
      | some q =>
        simp only [Option.map_some, Function.comp_apply]
        exact congrArg some (token_quotIndex_of_isCongruence C hcong q)
    rw [← htx, ← hty]
    exact stateEquiv_iff.1 h w
  have hsame : Q.SameBlock rx ry :=
    (P.sameBlock_sortByMin_iff rx ry).2 ((hopcroftPartition_token_sameBlock_iff C rx ry).2 hrxry)
  have hidx_eq : Q.indexOf rx = Q.indexOf ry := (Q.sameBlock_iff_indexOf_eq rx ry).1 hsame
  rw [← hqx, ← hqy]
  ext
  dsimp only [quotIndex]
  exact congrArg Fin.val hidx_eq

/-- Optimality over congruences: `C.minimize` has no more states than the quotient of `C` by any
congruence partition `Q`. -/
theorem minimize_size_le_of_congruence (C : Classifier α T) {Q : StatePartition C}
    (hcong : Q.IsCongruence) : C.minimize.size ≤ Q.blocks.length := by
  set P := C.hopcroftPartition C.token
  rw [minimize, size_quotient]
  let f : Fin P.blocks.length → Fin Q.blocks.length := fun k ↦ Q.indexOf (P.blockMin k)
  have hinj : Function.Injective f := by
    intro k₁ k₂ hfk
    have hsameQ : Q.SameBlock (P.blockMin k₁) (P.blockMin k₂) :=
      (Q.sameBlock_iff_indexOf_eq _ _).2 hfk
    have heq : C.StateEquiv (P.blockMin k₁) (P.blockMin k₂) :=
      Q.stateEquiv_of_isCongruence hcong hsameQ
    have hsameP : P.SameBlock (P.blockMin k₁) (P.blockMin k₂) :=
      (hopcroftPartition_token_sameBlock_iff C _ _).2 heq
    have hidx := (P.sameBlock_iff_indexOf_eq _ _).1 hsameP
    rw [(P.indexOf_eq_iff _ k₁).2 (P.blockMin_mem k₁),
      (P.indexOf_eq_iff _ k₂).2 (P.blockMin_mem k₂)] at hidx
    exact hidx
  have hcard := Fintype.card_le_of_injective f hinj
  simpa using hcard

/-- Every state of `C` is reachable from `C.start` by a deterministic run. -/
def AllStatesReachable (C : Classifier α T) : Prop :=
  ∀ i : Fin C.size, ∃ w : List α, C.runDet C.start w = some i

/-- Myhill–Nerode minimality: if every state of `C` is reachable from `C.start`, then `C.minimize`
has minimum state count among all deterministic classifiers realizing the same optional token
function `w ↦ (runDet start w).map token`. -/
theorem minimize_size_le_of_reachable (C D : Classifier α T) (hreach : C.AllStatesReachable)
    (heq : ∀ w : List α, (D.runDet D.start w).map D.token = (C.runDet C.start w).map C.token) :
    C.minimize.size ≤ D.size := by
  set P := C.hopcroftPartition C.token
  rw [minimize, size_quotient]
  have hmap : ∀ k : Fin P.blocks.length,
      ∃ d : Fin D.size, ∃ w : List α,
        C.runDet C.start w = some (P.blockMin k) ∧ D.runDet D.start w = some d := by
    intro k
    obtain ⟨w, hw⟩ := hreach (P.blockMin k)
    have hdw := heq w
    rw [hw, Option.map_some] at hdw
    cases hd : D.runDet D.start w with
    | none => rw [hd] at hdw; simp at hdw
    | some d => exact ⟨d, w, hw, hd⟩
  let g : Fin P.blocks.length → Fin D.size := fun k ↦ Classical.choose (hmap k)
  have hinj : Function.Injective g := by
    intro k₁ k₂ hgk
    obtain ⟨w₁, hw₁C, hw₁D⟩ := Classical.choose_spec (hmap k₁)
    obtain ⟨w₂, hw₂C, hw₂D⟩ := Classical.choose_spec (hmap k₂)
    have hst : C.StateEquiv (P.blockMin k₁) (P.blockMin k₂) := by
      rw [stateEquiv_iff]
      intro u
      have h1 : (C.runDet (P.blockMin k₁) u).map C.token =
          (C.runDet C.start (w₁ ++ u)).map C.token := by
        rw [runDet_append, hw₁C, Option.bind_some]
      have h2 : (C.runDet (P.blockMin k₂) u).map C.token =
          (C.runDet C.start (w₂ ++ u)).map C.token := by
        rw [runDet_append, hw₂C, Option.bind_some]
      have hd1 : (D.runDet (g k₁) u).map D.token =
          (D.runDet D.start (w₁ ++ u)).map D.token := by
        rw [runDet_append, hw₁D, Option.bind_some]
      have hd2 : (D.runDet (g k₂) u).map D.token =
          (D.runDet D.start (w₂ ++ u)).map D.token := by
        rw [runDet_append, hw₂D, Option.bind_some]
      rw [h1, ← heq (w₁ ++ u), ← hd1, hgk, hd2, heq (w₂ ++ u), ← h2]
    have hsame : P.SameBlock (P.blockMin k₁) (P.blockMin k₂) :=
      (hopcroftPartition_token_sameBlock_iff C _ _).2 hst
    have hidx := (P.sameBlock_iff_indexOf_eq _ _).1 hsame
    rw [(P.indexOf_eq_iff _ k₁).2 (P.blockMin_mem k₁),
      (P.indexOf_eq_iff _ k₂).2 (P.blockMin_mem k₂)] at hidx
    exact hidx
  have hcard := Fintype.card_le_of_injective g hinj
  simpa using hcard

end Minimization

end

end Classifier

end Papers.arxiv_2209_10313
