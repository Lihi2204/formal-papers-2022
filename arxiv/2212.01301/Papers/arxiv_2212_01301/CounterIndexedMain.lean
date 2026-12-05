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

public import Papers.arxiv_2212_01301.CounterIndexedGrammars
public import Papers.arxiv_2212_01301.EffectiveUFIN
public import Papers.arxiv_2212_01301.Lem0

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Section 6 Main Theorems: Characterizations and Decidability of `ILIN_c`, `IRLIN_c`, and `UFIN_c`

This module formalizes the main theorems of Section 6 (`main.tex:1006-1211`) of Oscar H. Ibarra and
Ian McQuillan, "Semilinearity of Families of Languages" (`arXiv:2212.01301`):

## Main results

- `lemma_lem1`: **Lemma `lem1`** (`main.tex:1006`) — `L₁ ∈ ILIN → L₂ ∈ NCM → L₁ ⊓ L₂ ∈ ILIN_c`.
- `cor1_ilinC`: **Corollary `cor1`** (`main.tex:1031`) — `h(L₁ ⊓ L₂) ∈ ILIN_c`.
- `lemma_lem2`: **Lemma `lem2`** (`main.tex:1038`) — converse decomposition for `ILIN_c`.
- `prop_thm1`: **Proposition `thm1`** (`main.tex:1064`) — characterization of `ILIN_c`.
- `ilinC_Family_le_aflNcmClosure_ilinFamily`: `ILIN_c ≤ F̂_NCM(ILIN)`.
- `cor_ilinC_effective_decidable`: **Corollary (`main.tex:1078`)** — effective semilinearity,
  decidable emptiness, membership (`IsRecursive`), and infiniteness for `ILIN_c`, and
  `ILIN_c < recursiveFamily`.
- `prop_thm2`: **Proposition `thm2`** (`main.tex:1110`) — `IRLIN_c = NPCM`.
- `prop_thm3`: **Proposition `thm3`** (`main.tex:1192`) — characterization of `UFIN_c`.
- `ufinC_Family_le_aflNcmClosure_ufinFamily`: `UFIN_c ≤ F̂_NCM(UFIN)`.
- `cor_ufinC_effective_decidable`: **Corollary (`main.tex:1203`)** — effective semilinearity,
  decidable emptiness, membership (`IsRecursive`), and infiniteness for `UFIN_c`, and
  `UFIN_c < recursiveFamily`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability Pointwise
open Cslib Cslib.Language Cslib.Automata

/-! ### Construction B: Counterless Indexed Grammar with Prefix Counter Symbols (`main.tex:1045`) -/

private abbrev PushRuleId {V I α : Type} {k : ℕ} (G : CounterIndexedGrammar V I α k) :=
  { r : V × V × I × (Fin k → ℕ) // r ∈ G.pushRules }

private def counterPrefix {V' α : Type} {k : ℕ} (c : Fin k → ℕ) : List (V' ⊕ (α ⊕ Fin k)) :=
  (List.finRange k).flatMap fun i => List.replicate (c i) (Sum.inr (Sum.inr i))

private lemma rhsVars_counterPrefix {V' α : Type} {k : ℕ} (c : Fin k → ℕ) :
    rhsVars (counterPrefix (V' := V') (α := α) c) = [] := by
  have hgen : ∀ l : List (Fin k),
      rhsVars (l.flatMap fun i => List.replicate (c i) (Sum.inr (Sum.inr i) : V' ⊕ (α ⊕ Fin k))) =
        [] := by
    intro l; induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, rhsVars_append, ih, List.append_nil]
      induction c i with
      | zero => rfl
      | succ m ihm =>
        rw [List.replicate_succ, rhsVars_cons_inr]
        exact ihm
  exact hgen (List.finRange k)

private lemma isRightLinearRHS_counterPrefix_append {V' α : Type} {k : ℕ} (c : Fin k → ℕ)
    {r : List (V' ⊕ (α ⊕ Fin k))} (hr : IsRightLinearRHS r) :
    IsRightLinearRHS (counterPrefix c ++ r) := by
  have hcp : counterPrefix (V' := V') (α := α) c =
      ((List.finRange k).flatMap fun i => List.replicate (c i) (Sum.inr i)).map Sum.inr := by
    simp only [counterPrefix, List.map_flatMap, List.map_replicate]
  rw [hcp]
  rw [isRightLinearRHS_iff] at hr ⊢
  rcases hr with ⟨u, rfl⟩ | ⟨u, B, rfl⟩
  · left; refine ⟨((List.finRange k).flatMap fun i => List.replicate (c i) (Sum.inr i)) ++ u, ?_⟩
    rw [List.map_append]
  · right
    refine ⟨((List.finRange k).flatMap fun i => List.replicate (c i) (Sum.inr i)) ++ u, B, ?_⟩
    rw [List.map_append, List.append_assoc]

private lemma counterPrefix_count {V' α : Type} {k : ℕ} (c : Fin k → ℕ) (j : Fin k) :
    rhsCounterCount (counterPrefix (V' := V') (α := α) c) j = c j := by
  rw [rhsCounterCount_apply]
  have hgen : ∀ l : List (Fin k), l.Nodup →
      ((l.flatMap fun i =>
        List.replicate (c i) (Sum.inr (Sum.inr i) : V' ⊕ (α ⊕ Fin k))).filterMap
          fun | Sum.inr (Sum.inr i) => some i | _ => none).count j =
      if j ∈ l then c j else 0 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.filterMap_append, List.count_append, ih hnd.2]
      have hrep : ((List.replicate (c i)
          (Sum.inr (Sum.inr i) : V' ⊕ (α ⊕ Fin k))).filterMap
            fun | Sum.inr (Sum.inr t) => some t | _ => none).count j =
          if j = i then c i else 0 := by
        induction c i with
        | zero => simp
        | succ m ihm =>
          simp only [List.replicate_succ, List.filterMap_cons, List.count_cons, beq_iff_eq, ihm]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, Ne.symm hji]
      rw [hrep]
      by_cases hji : j = i
      · subst hji; simp [hnd.1]
      · simp [hji]
  have h := hgen (List.finRange k) (List.nodup_finRange k)
  have hmem : j ∈ List.finRange k := List.mem_finRange j
  simp only [hmem, ↓reduceIte] at h
  refine (congrArg (List.count j) ?_).trans h
  exact List.filterMap_congr fun x _ => by
    rcases x with _ | (_ | _) <;> rfl

private def liftRhsToC {V' V α : Type} {k : ℕ} (fV : V → V') (rhs : List (V ⊕ α)) :
    List (V' ⊕ (α ⊕ Fin k)) :=
  rhs.map fun | Sum.inl A => Sum.inl (fV A) | Sum.inr a => Sum.inr (Sum.inl a)

private lemma liftRhsToC_cons_inl {V' V α : Type} {k : ℕ} (fV : V → V') (A : V)
    (rhs : List (V ⊕ α)) :
    liftRhsToC (k := k) fV (Sum.inl A :: rhs) = Sum.inl (fV A) :: liftRhsToC fV rhs := rfl

private lemma liftRhsToC_cons_inr {V' V α : Type} {k : ℕ} (fV : V → V') (a : α)
    (rhs : List (V ⊕ α)) :
    liftRhsToC (k := k) fV (Sum.inr a :: rhs) = Sum.inr (Sum.inl a) :: liftRhsToC fV rhs := rfl

private lemma rhsVars_liftRhsToC {V' V α : Type} {k : ℕ} (fV : V → V') (rhs : List (V ⊕ α)) :
    rhsVars (liftRhsToC (k := k) fV rhs) = (rhsVars rhs).map fV := by
  induction rhs with
  | nil => rfl
  | cons x rhs ih =>
    cases x with
    | inl A => rw [liftRhsToC_cons_inl, rhsVars_cons_inl, rhsVars_cons_inl, List.map_cons, ih]
    | inr a => rw [liftRhsToC_cons_inr, rhsVars_cons_inr, rhsVars_cons_inr, ih]

private lemma isRightLinearRHS_liftRhsToC {V' V α : Type} {k : ℕ} (fV : V → V')
    {rhs : List (V ⊕ α)} (hrl : IsRightLinearRHS rhs) :
    IsRightLinearRHS (liftRhsToC (k := k) fV rhs) := by
  rw [isRightLinearRHS_iff] at hrl ⊢
  rcases hrl with ⟨u, rfl⟩ | ⟨u, B, rfl⟩
  · left; exact ⟨u.map Sum.inl, by simp [liftRhsToC, List.map_map, Function.comp_def]⟩
  · right
    exact ⟨u.map Sum.inl, fV B, by simp [liftRhsToC, List.map_map, Function.comp_def]⟩

/-- Convert a `k`-counter indexed grammar `G` into a counterless indexed grammar over `α ⊕ Fin k`
emitting counter increments as prefix terminal strings `c₁^{d₁} ⋯ c_k^{d_k}` (`main.tex:1045-1055`),
splitting counter-carrying push rules via one right-linear intermediate nonterminal. -/
private noncomputable def counterIGToIG {V I α : Type} {k : ℕ}
    (G : CounterIndexedGrammar V I α k) :
    IndexedGrammar (V ⊕ PushRuleId G) I (α ⊕ Fin k) := by
  classical
  exact
    { start := Sum.inl G.start
      copyRules :=
        (G.copyRules.image fun r =>
          (Sum.inl r.1, counterPrefix r.2.2 ++ liftRhsToC Sum.inl r.2.1)) ∪
        (G.pushRules.attach.image fun r =>
          (Sum.inl r.1.1, counterPrefix r.1.2.2.2 ++ [Sum.inl (Sum.inr r)]))
      pushRules :=
        G.pushRules.attach.image fun r => (Sum.inr r, Sum.inl r.1.2.1, r.1.2.2.1)
      popRules :=
        G.popRules.image fun r =>
          (Sum.inl r.1, r.2.1, counterPrefix r.2.2.2 ++ liftRhsToC Sum.inl r.2.2.1) }

private lemma counterIGToIG_start {V I α : Type} {k : ℕ} (G : CounterIndexedGrammar V I α k) :
    (counterIGToIG G).start = Sum.inl G.start := rfl

private lemma counterIGToIG_isLinear {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} (hlin : G.IsLinear) :
    (counterIGToIG G).IsLinear := by
  classical
  rw [CounterIndexedGrammar.isLinear_iff, IndexedGrammar.isLinear_iff] at hlin
  rw [IndexedGrammar.isLinear_iff]
  constructor
  · intro r hr
    dsimp only [counterIGToIG] at hr
    rcases Finset.mem_union.mp hr with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨r₀, hr₀, rfl⟩
      have hu : (r₀.1, r₀.2.1) ∈ G.underlying.copyRules :=
        G.mem_underlying_copyRules.mpr ⟨r₀.2.2, hr₀⟩
      simpa [rhsVars_append, rhsVars_counterPrefix, rhsVars_liftRhsToC] using hlin.1 _ hu
    · rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rw [rhsVars_append, rhsVars_counterPrefix, List.nil_append, rhsVars_cons_inl, rhsVars_nil]
      exact le_rfl
  · intro r hr
    dsimp only [counterIGToIG] at hr
    rcases Finset.mem_image.mp hr with ⟨r₀, hr₀, rfl⟩
    have hu : (r₀.1, r₀.2.1, r₀.2.2.1) ∈ G.underlying.popRules :=
      G.mem_underlying_popRules.mpr ⟨r₀.2.2.2, hr₀⟩
    simpa [rhsVars_append, rhsVars_counterPrefix, rhsVars_liftRhsToC] using hlin.2 _ hu

private lemma counterIGToIG_isRightLinear {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} (hrl : G.IsRightLinear) :
    (counterIGToIG G).IsRightLinear := by
  classical
  rw [CounterIndexedGrammar.isRightLinear_iff, IndexedGrammar.isRightLinear_iff] at hrl
  rw [IndexedGrammar.isRightLinear_iff]
  constructor
  · intro r hr
    dsimp only [counterIGToIG] at hr
    rcases Finset.mem_union.mp hr with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨r₀, hr₀, rfl⟩
      have hu : (r₀.1, r₀.2.1) ∈ G.underlying.copyRules :=
        G.mem_underlying_copyRules.mpr ⟨r₀.2.2, hr₀⟩
      exact isRightLinearRHS_counterPrefix_append _ (isRightLinearRHS_liftRhsToC _ (hrl.1 _ hu))
    · rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      exact isRightLinearRHS_counterPrefix_append _
        (isRightLinearRHS_iff.mpr (Or.inr ⟨[], _, rfl⟩))
  · intro r hr
    dsimp only [counterIGToIG] at hr
    rcases Finset.mem_image.mp hr with ⟨r₀, hr₀, rfl⟩
    have hu : (r₀.1, r₀.2.1, r₀.2.2.1) ∈ G.underlying.popRules :=
      G.mem_underlying_popRules.mpr ⟨r₀.2.2.2, hr₀⟩
    exact isRightLinearRHS_counterPrefix_append _ (isRightLinearRHS_liftRhsToC _ (hrl.2 _ hu))

private def projToCSym {V I α : Type} {k : ℕ} {G : CounterIndexedGrammar V I α k} :
    (((V ⊕ PushRuleId G) × List I) ⊕ (α ⊕ Fin k)) → Option ((V × List I) ⊕ α)
  | Sum.inl (Sum.inl A, σ) => some (Sum.inl (A, σ))
  | Sum.inl (Sum.inr r, σ) => some (Sum.inl (r.1.1, σ))
  | Sum.inr (Sum.inl a) => some (Sum.inr a)
  | Sum.inr (Sum.inr _) => none

private def projToCForm {V I α : Type} {k : ℕ} {G : CounterIndexedGrammar V I α k}
    (s : IndexedForm (V ⊕ PushRuleId G) I (α ⊕ Fin k)) : IndexedForm V I α :=
  s.filterMap (projToCSym (G := G))

private lemma projToCForm_nil {V I α : Type} {k : ℕ} {G : CounterIndexedGrammar V I α k} :
    projToCForm (G := G) [] = [] := rfl

private lemma projToCForm_append {V I α : Type} {k : ℕ} {G : CounterIndexedGrammar V I α k}
    (s₁ s₂ : IndexedForm (V ⊕ PushRuleId G) I (α ⊕ Fin k)) :
    projToCForm (G := G) (s₁ ++ s₂) = projToCForm (G := G) s₁ ++ projToCForm (G := G) s₂ :=
  List.filterMap_append

private lemma projToCForm_cons_inl_inl {V I α : Type} {k : ℕ} {G : CounterIndexedGrammar V I α k}
    (A : V) (σ : List I) (s : IndexedForm (V ⊕ PushRuleId G) I (α ⊕ Fin k)) :
    projToCForm (G := G) (Sum.inl (Sum.inl A, σ) :: s) =
      Sum.inl (A, σ) :: projToCForm (G := G) s := rfl

private lemma projToCForm_cons_inl_inr {V I α : Type} {k : ℕ} {G : CounterIndexedGrammar V I α k}
    (r : PushRuleId G) (σ : List I) (s : IndexedForm (V ⊕ PushRuleId G) I (α ⊕ Fin k)) :
    projToCForm (G := G) (Sum.inl (Sum.inr r, σ) :: s) =
      Sum.inl (r.1.1, σ) :: projToCForm (G := G) s := rfl

private lemma projToCForm_cons_inr_inl {V I α : Type} {k : ℕ} {G : CounterIndexedGrammar V I α k}
    (a : α) (s : IndexedForm (V ⊕ PushRuleId G) I (α ⊕ Fin k)) :
    projToCForm (G := G) (Sum.inr (Sum.inl a) :: s) =
      Sum.inr a :: projToCForm (G := G) s := rfl

private lemma projToCForm_cons_inr_inr {V I α : Type} {k : ℕ} {G : CounterIndexedGrammar V I α k}
    (i : Fin k) (s : IndexedForm (V ⊕ PushRuleId G) I (α ⊕ Fin k)) :
    projToCForm (G := G) (Sum.inr (Sum.inr i) :: s) = projToCForm (G := G) s := rfl

private lemma projToCForm_map_inr {V I α : Type} {k : ℕ} {G : CounterIndexedGrammar V I α k}
    (w : List (α ⊕ Fin k)) :
    projToCForm (G := G) (w.map Sum.inr) = (eraseRightHom α (Fin k) w).map Sum.inr := by
  induction w with
  | nil => simp [projToCForm_nil]
  | cons x w ih =>
    cases x with
    | inl a =>
      rw [List.map_cons, projToCForm_cons_inr_inl, ih]
      conv_rhs => rw [Language.Hom.map_cons, eraseRightHom_inl, List.singleton_append,
        List.map_cons]
    | inr i =>
      rw [List.map_cons, projToCForm_cons_inr_inr, ih]
      conv_rhs => rw [Language.Hom.map_cons, eraseRightHom_inr, List.nil_append]

private def pendingCount {V I α : Type} {k : ℕ} {G : CounterIndexedGrammar V I α k}
    (s : IndexedForm (V ⊕ PushRuleId G) I (α ⊕ Fin k)) : Fin k → ℕ :=
  s.foldr (fun x acc =>
    match x with
    | Sum.inl (Sum.inr r, _) => r.1.2.2.2 + acc
    | _ => acc) 0

private lemma pendingCount_append {V I α : Type} {k : ℕ} {G : CounterIndexedGrammar V I α k}
    (s₁ s₂ : IndexedForm (V ⊕ PushRuleId G) I (α ⊕ Fin k)) :
    pendingCount (G := G) (s₁ ++ s₂) = pendingCount (G := G) s₁ + pendingCount (G := G) s₂ := by
  induction s₁ with
  | nil => simp [pendingCount]
  | cons x s₁ ih =>
    cases x with
    | inr _ => simpa [pendingCount] using ih
    | inl p =>
      rcases p with ⟨A | r, σ⟩
      · simpa [pendingCount] using ih
      · simp only [pendingCount, List.cons_append, List.foldr_cons] at ih ⊢
        rw [ih, add_assoc]

private lemma projToCForm_attachIdx_counterPrefix {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} (σ : List I) (c : Fin k → ℕ) :
    projToCForm (G := G) (attachIdx σ (counterPrefix c)) = [] := by
  have hgen : ∀ l : List (Fin k),
      projToCForm (G := G) (attachIdx σ (l.flatMap fun i =>
        List.replicate (c i) (Sum.inr (Sum.inr i) : (V ⊕ PushRuleId G) ⊕ (α ⊕ Fin k)))) = [] := by
    intro l; induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, attachIdx_append, projToCForm_append, ih, List.append_nil]
      induction c i with
      | zero => rfl
      | succ m ihm =>
        rw [List.replicate_succ, attachIdx_cons_inr, projToCForm_cons_inr_inr]
        exact ihm
  exact hgen (List.finRange k)

private lemma pendingCount_attachIdx_counterPrefix {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} (σ : List I) (c : Fin k → ℕ) :
    pendingCount (G := G) (attachIdx σ (counterPrefix c)) = 0 := by
  have hgen : ∀ l : List (Fin k),
      pendingCount (G := G) (attachIdx σ (l.flatMap fun i =>
        List.replicate (c i) (Sum.inr (Sum.inr i) : (V ⊕ PushRuleId G) ⊕ (α ⊕ Fin k)))) = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, attachIdx_append, pendingCount_append, ih, add_zero]
      induction c i with
      | zero => rfl
      | succ m ihm => simpa [List.replicate_succ, pendingCount] using ihm
  exact hgen (List.finRange k)

private lemma projToCForm_attachIdx_liftRhs {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} (σ : List I) (rhs : List (V ⊕ α)) :
    projToCForm (G := G) (attachIdx σ (liftRhsToC Sum.inl rhs)) = attachIdx σ rhs := by
  induction rhs with
  | nil => rfl
  | cons x rhs ih =>
    cases x with
    | inl A =>
      rw [liftRhsToC_cons_inl, attachIdx_cons_inl, projToCForm_cons_inl_inl, attachIdx_cons_inl, ih]
    | inr a =>
      rw [liftRhsToC_cons_inr, attachIdx_cons_inr, projToCForm_cons_inr_inl, attachIdx_cons_inr, ih]

private lemma pendingCount_attachIdx_liftRhs {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} (σ : List I) (rhs : List (V ⊕ α)) :
    pendingCount (G := G) (attachIdx σ (liftRhsToC Sum.inl rhs)) = 0 := by
  induction rhs with
  | nil => rfl
  | cons x rhs ih => cases x <;> simpa [pendingCount, liftRhsToC] using ih

private lemma formCounterCount_attachIdx_liftRhs {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} (σ : List I) (rhs : List (V ⊕ α)) :
    formCounterCount (attachIdx σ (liftRhsToC (V' := V ⊕ PushRuleId G) (k :=
      k) Sum.inl rhs)) = 0 := by
  rw [formCounterCount_attachIdx]
  ext i
  rw [rhsCounterCount_apply, Pi.zero_apply]
  induction rhs with
  | nil => rfl
  | cons x rhs ih =>
    cases x with
    | inl A => rw [liftRhsToC_cons_inl]; exact ih
    | inr a => rw [liftRhsToC_cons_inr]; exact ih

private lemma formVars_projToCForm {V I α : Type} {k : ℕ} {G : CounterIndexedGrammar V I α k}
    (s : IndexedForm (V ⊕ PushRuleId G) I (α ⊕ Fin k)) :
    formVars (projToCForm (G := G) s) = formVars s := by
  induction s with
  | nil => simp [projToCForm_nil]
  | cons x s ih =>
    cases x with
    | inl p =>
      rcases p with ⟨A | r, σ⟩
      · rw [projToCForm_cons_inl_inl, formVars_cons_inl, formVars_cons_inl, ih]
      · rw [projToCForm_cons_inl_inr, formVars_cons_inl, formVars_cons_inl, ih]
    | inr a =>
      rcases a with a | i
      · rw [projToCForm_cons_inr_inl, formVars_cons_inr, formVars_cons_inr, ih]
      · rw [projToCForm_cons_inr_inr, formVars_cons_inr, ih]

private lemma counterIGToIG_isUncontrolledIndex {V I α : Type} {k : ℕ}
    {G : CounterIndexedGrammar V I α k} {r : ℕ} (hu : G.IsUncontrolledIndex r) :
    (counterIGToIG G).IsUncontrolledIndex r := by
  classical
  have hstep : ∀ {s₁ s₂ : IndexedForm (V ⊕ PushRuleId G) I (α ⊕ Fin k)},
      (counterIGToIG G).Step s₁ s₂ →
      G.underlying.Derives (projToCForm (G := G) s₁) (projToCForm (G := G) s₂) := by
    intro s₁ s₂ hs
    cases hs with
    | @copy pre post A σ rhs htr =>
      dsimp only [counterIGToIG] at htr
      rcases Finset.mem_union.mp htr with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨⟨A₀, rhs₀, c₀⟩, htrG, hEq⟩
        injection hEq with hA hrhs; subst hA; subst hrhs
        have huR : (A₀, rhs₀) ∈ G.underlying.copyRules :=
          G.mem_underlying_copyRules.mpr ⟨c₀, htrG⟩
        have hst := IndexedGrammar.Step.copy (G := G.underlying)
          (pre := projToCForm (G := G) pre) (post := projToCForm (G := G) post) (σ := σ) huR
        rw [projToCForm_append, projToCForm_cons_inl_inl, projToCForm_append, projToCForm_append,
          attachIdx_append, projToCForm_append, projToCForm_attachIdx_counterPrefix,
          projToCForm_attachIdx_liftRhs, List.nil_append]
        exact IndexedGrammar.Derives.single hst
      · rcases Finset.mem_image.mp h2 with ⟨rr, _, hEq⟩
        injection hEq with hA hrhs; subst hA; subst hrhs
        have h1 : projToCForm (G := G) (pre ++ attachIdx σ (counterPrefix rr.1.2.2.2 ++
            [Sum.inl (Sum.inr rr)]) ++ post) =
            projToCForm (G := G) (pre ++ Sum.inl (Sum.inl rr.1.1, σ) :: post) := by
          simp only [projToCForm_append, projToCForm_cons_inl_inl, attachIdx_append,
            attachIdx_cons_inl, attachIdx_nil, projToCForm_cons_inl_inr,
            projToCForm_attachIdx_counterPrefix, List.nil_append, List.append_assoc,
            List.singleton_append]
        rw [h1]; exact .refl _
    | @push pre post A B f σ htr =>
      dsimp only [counterIGToIG] at htr
      rcases Finset.mem_image.mp htr with ⟨rr, _, hEq⟩
      injection hEq with hA hpair; injection hpair with hB hf; subst hA; subst hB; subst hf
      have huR : (rr.1.1, rr.1.2.1, rr.1.2.2.1) ∈ G.underlying.pushRules :=
        G.mem_underlying_pushRules.mpr ⟨rr.1.2.2.2, rr.2⟩
      have hst := IndexedGrammar.Step.push (G := G.underlying)
        (pre := projToCForm (G := G) pre) (post := projToCForm (G := G) post) (σ := σ) huR
      rw [projToCForm_append, projToCForm_cons_inl_inr, projToCForm_append,
        projToCForm_cons_inl_inl]
      exact IndexedGrammar.Derives.single hst
    | @pop pre post A f σ rhs htr =>
      dsimp only [counterIGToIG] at htr
      rcases Finset.mem_image.mp htr with ⟨⟨A₀, f₀, rhs₀, c₀⟩, htrG, hEq⟩
      injection hEq with hA hpair; injection hpair with hf hrhs; subst hA; subst hf; subst hrhs
      have huR : (A₀, f₀, rhs₀) ∈ G.underlying.popRules :=
        G.mem_underlying_popRules.mpr ⟨c₀, htrG⟩
      have hst := IndexedGrammar.Step.pop (G := G.underlying)
        (pre := projToCForm (G := G) pre) (post := projToCForm (G := G) post) (σ := σ) huR
      rw [projToCForm_append, projToCForm_cons_inl_inl, projToCForm_append, projToCForm_append,
        attachIdx_append, projToCForm_append, projToCForm_attachIdx_counterPrefix,
        projToCForm_attachIdx_liftRhs, List.nil_append]
      exact IndexedGrammar.Derives.single hst
  have hder : ∀ {s₁ s₂ : IndexedForm (V ⊕ PushRuleId G) I (α ⊕ Fin k)},
      (counterIGToIG G).Derives s₁ s₂ →
      G.underlying.Derives (projToCForm (G := G) s₁) (projToCForm (G := G) s₂) := by
    intro s₁ s₂ hd
    refine hd.tail_induction_on
      (P := fun s => G.underlying.Derives (projToCForm (G := G) s₁) (projToCForm (G := G) s))
      (.refl _) ?_
    intro _ _ _ hs ih
    exact ih.trans (hstep hs)
  rw [CounterIndexedGrammar.isUncontrolledIndex_iff, IndexedGrammar.isUncontrolledIndex_iff] at hu
  rw [IndexedGrammar.isUncontrolledIndex_iff]
  intro s' w h1 h2
  have hd1 := hder h1
  have hd2 := hder h2
  rw [projToCForm_map_inr] at hd2
  rw [← formVars_projToCForm (G := G) s']
  have hstart : projToCForm (G := G) [Sum.inl ((counterIGToIG G).start, [])] =
      [Sum.inl (G.underlying.start, [])] := by
    rw [counterIGToIG_start, G.underlying_start]; rfl
  rw [hstart] at hd1
  exact hu (projToCForm (G := G) s') (eraseRightHom α (Fin k) w) hd1 hd2

private lemma counterIGToIG_lang {V I α : Type} {k : ℕ}
    (G : CounterIndexedGrammar V I α k) :
    G.lang =
      ((counterIGToIG G).lang ⊓
        { w | ∀ i j : Fin k, parikh w (Sum.inr i) = parikh w (Sum.inr j) }).image
        (eraseRightHom α (Fin k)) := by
  classical
  let G1 := counterIGToIG G
  have hpend_inr : ∀ w : List (α ⊕ Fin k), pendingCount (G := G) (w.map Sum.inr) = 0 := by
    intro w; induction w with | nil => rfl | cons x w ih => simpa [pendingCount] using ih
  have hsound : ∀ {s : IndexedForm (V ⊕ PushRuleId G) I (α ⊕ Fin k)},
      G1.Derives [Sum.inl (G1.start, [])] s →
      ∃ n : Fin k → ℕ, formCounterCount s = n + pendingCount (G := G) s ∧
        G.Derives ([Sum.inl (G.start, [])], 0) (projToCForm (G := G) s, n) := by
    intro s hd
    refine hd.tail_induction_on
      (P := fun s => ∃ n : Fin k → ℕ, formCounterCount s = n + pendingCount (G := G) s ∧
        G.Derives ([Sum.inl (G.start, [])], 0) (projToCForm (G := G) s, n))
      ⟨0, by rw [counterIGToIG_start]; simp [formCounterCount_singleton_inl, pendingCount],
        by rw [counterIGToIG_start]; exact .refl _⟩ ?_
    intro s₁ s₂ _ hs ⟨n, hcnt, hder⟩
    cases hs with
    | @copy pre post A σ rhs htr =>
      dsimp only [G1, counterIGToIG] at htr
      rcases Finset.mem_union.mp htr with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨⟨A₀, rhs₀, c₀⟩, htrG, hEq⟩
        injection hEq with hA hrhs; subst hA; subst hrhs
        refine ⟨n + c₀, ?_, ?_⟩
        · rw [formCounterCount_append, formCounterCount_append, attachIdx_append,
            formCounterCount_append, formCounterCount_attachIdx,
            formCounterCount_attachIdx_liftRhs, add_zero]
          rw [pendingCount_append, pendingCount_append, pendingCount_append,
            pendingCount_attachIdx_counterPrefix, pendingCount_attachIdx_liftRhs, zero_add]
          have hcp : rhsCounterCount (counterPrefix (V' := V ⊕ PushRuleId G) (α := α) c₀) = c₀ := by
            ext j; exact counterPrefix_count c₀ j
          rw [hcp]
          have hpre_c : formCounterCount (pre ++ Sum.inl (Sum.inl A₀, σ) :: post) =
              formCounterCount pre + formCounterCount post := by
            rw [formCounterCount_append, formCounterCount_cons_inl]
          have hpre_p : pendingCount (G := G) (pre ++ Sum.inl (Sum.inl A₀, σ) :: post) =
              pendingCount (G := G) pre + pendingCount (G := G) post := by
            rw [pendingCount_append]; rfl
          rw [hpre_c, hpre_p] at hcnt
          calc formCounterCount pre + c₀ + formCounterCount post
              = formCounterCount pre + formCounterCount post + c₀ := by abel
            _ = n + (pendingCount (G := G) pre + pendingCount (G := G) post) + c₀ := by rw [hcnt]
            _ = n + c₀ + (pendingCount (G := G) pre + pendingCount (G := G) post) := by abel
        · have hst := CounterIndexedGrammar.Step.copy (G := G) (pre := projToCForm (G := G) pre)
            (post := projToCForm (G := G) post) (σ := σ) (n := n) htrG
          have heq_f : projToCForm (G := G) (pre ++ attachIdx σ (counterPrefix c₀ ++
              liftRhsToC Sum.inl rhs₀) ++ post) =
              projToCForm (G := G) pre ++ attachIdx σ rhs₀ ++ projToCForm (G := G) post := by
            simp only [projToCForm_append, attachIdx_append, projToCForm_attachIdx_counterPrefix,
              projToCForm_attachIdx_liftRhs, List.nil_append]
          have heq_1 : projToCForm (G := G) (pre ++ Sum.inl (Sum.inl A₀, σ) :: post) =
              projToCForm (G := G) pre ++ Sum.inl (A₀, σ) :: projToCForm (G := G) post := by
            rw [projToCForm_append, projToCForm_cons_inl_inl]
          rw [heq_1] at hder
          rw [heq_f]
          exact hder.trans (.single hst)
      · rcases Finset.mem_image.mp h2 with ⟨rr, _, hEq⟩
        injection hEq with hA hrhs; subst hA; subst hrhs
        refine ⟨n, ?_, ?_⟩
        · rw [formCounterCount_append, formCounterCount_append, attachIdx_append,
            formCounterCount_append, formCounterCount_attachIdx]
          have hcp : rhsCounterCount (counterPrefix (V' := V ⊕ PushRuleId G) (α := α) rr.1.2.2.2) =
              rr.1.2.2.2 := by
            ext j; exact counterPrefix_count rr.1.2.2.2 j
          rw [hcp, attachIdx_cons_inl, attachIdx_nil, formCounterCount_singleton_inl, add_zero]
          rw [pendingCount_append, pendingCount_append, pendingCount_append,
            pendingCount_attachIdx_counterPrefix, zero_add]
          have hsing_p : pendingCount (G := G) [Sum.inl (Sum.inr rr, σ)] = rr.1.2.2.2 := by
            simp [pendingCount]
          rw [hsing_p]
          have hpre_c : formCounterCount (pre ++ Sum.inl (Sum.inl rr.1.1, σ) :: post) =
              formCounterCount pre + formCounterCount post := by
            rw [formCounterCount_append, formCounterCount_cons_inl]
          have hpre_p : pendingCount (G := G) (pre ++ Sum.inl (Sum.inl rr.1.1, σ) :: post) =
              pendingCount (G := G) pre + pendingCount (G := G) post := by
            rw [pendingCount_append]; rfl
          rw [hpre_c, hpre_p] at hcnt
          calc formCounterCount pre + rr.1.2.2.2 + formCounterCount post
              = (formCounterCount pre + formCounterCount post) + rr.1.2.2.2 := by abel
            _ = n + (pendingCount (G := G) pre + pendingCount (G := G) post) + rr.1.2.2.2 := by
                rw [hcnt]
            _ = n + (pendingCount (G := G) pre + rr.1.2.2.2 + pendingCount (G := G) post) := by
                abel
        · have heq : projToCForm (G := G) (pre ++ attachIdx σ (counterPrefix rr.1.2.2.2 ++
              [Sum.inl (Sum.inr rr)]) ++ post) =
              projToCForm (G := G) (pre ++ Sum.inl (Sum.inl rr.1.1, σ) :: post) := by
            simp only [projToCForm_append, projToCForm_cons_inl_inl, attachIdx_append,
              attachIdx_cons_inl, attachIdx_nil, projToCForm_cons_inl_inr,
              projToCForm_attachIdx_counterPrefix, List.nil_append, List.append_assoc,
              List.singleton_append]
          rw [heq]; exact hder
    | @push pre post A B f σ htr =>
      dsimp only [G1, counterIGToIG] at htr
      rcases Finset.mem_image.mp htr with ⟨rr, _, hEq⟩
      injection hEq with hA hpair; injection hpair with hB hf; subst hA; subst hB; subst hf
      refine ⟨n + rr.1.2.2.2, ?_, ?_⟩
      · have hpre_c1 : formCounterCount (pre ++ Sum.inl (Sum.inr rr, σ) :: post) =
            formCounterCount pre + formCounterCount post := by
          rw [formCounterCount_append, formCounterCount_cons_inl]
        have hpre_c2 : formCounterCount (pre ++ Sum.inl (Sum.inl rr.1.2.1, rr.1.2.2.1 :: σ) :: post)
            = formCounterCount pre + formCounterCount post := by
          rw [formCounterCount_append, formCounterCount_cons_inl]
        have hpre_p1 : pendingCount (G := G) (pre ++ Sum.inl (Sum.inr rr, σ) :: post) =
            pendingCount (G := G) pre + rr.1.2.2.2 + pendingCount (G := G) post := by
          rw [pendingCount_append]; simp [pendingCount]; abel
        have hpre_p2 : pendingCount (G := G)
            (pre ++ Sum.inl (Sum.inl rr.1.2.1, rr.1.2.2.1 :: σ) :: post) =
            pendingCount (G := G) pre + pendingCount (G := G) post := by
          rw [pendingCount_append]; rfl
        rw [hpre_c1, hpre_p1] at hcnt
        rw [hpre_c2, hpre_p2, hcnt]
        abel
      · have hst := CounterIndexedGrammar.Step.push (G := G) (pre := projToCForm (G := G) pre)
          (post := projToCForm (G := G) post) (σ := σ) (n := n) rr.2
        have heq1 : projToCForm (G := G) (pre ++ Sum.inl (Sum.inr rr, σ) :: post) =
            projToCForm (G := G) pre ++ Sum.inl (rr.1.1, σ) :: projToCForm (G := G) post := by
          rw [projToCForm_append, projToCForm_cons_inl_inr]
        have heq2 : projToCForm (G := G)
            (pre ++ Sum.inl (Sum.inl rr.1.2.1, rr.1.2.2.1 :: σ) :: post) =
            projToCForm (G := G) pre ++ Sum.inl (rr.1.2.1, rr.1.2.2.1 :: σ) ::
              projToCForm (G := G) post := by
          rw [projToCForm_append, projToCForm_cons_inl_inl]
        rw [heq1] at hder
        rw [heq2]
        exact hder.trans (.single hst)
    | @pop pre post A f σ rhs htr =>
      dsimp only [G1, counterIGToIG] at htr
      rcases Finset.mem_image.mp htr with ⟨⟨A₀, f₀, rhs₀, c₀⟩, htrG, hEq⟩
      injection hEq with hA hpair; injection hpair with hf hrhs; subst hA; subst hf; subst hrhs
      refine ⟨n + c₀, ?_, ?_⟩
      · rw [formCounterCount_append, formCounterCount_append, attachIdx_append,
          formCounterCount_append, formCounterCount_attachIdx,
          formCounterCount_attachIdx_liftRhs, add_zero]
        rw [pendingCount_append, pendingCount_append, pendingCount_append,
          pendingCount_attachIdx_counterPrefix, pendingCount_attachIdx_liftRhs, zero_add]
        have hcp : rhsCounterCount (counterPrefix (V' := V ⊕ PushRuleId G) (α := α) c₀) = c₀ := by
          ext j; exact counterPrefix_count c₀ j
        rw [hcp]
        have hpre_c : formCounterCount (pre ++ Sum.inl (Sum.inl A₀, f₀ :: σ) :: post) =
            formCounterCount pre + formCounterCount post := by
          rw [formCounterCount_append, formCounterCount_cons_inl]
        have hpre_p : pendingCount (G := G) (pre ++ Sum.inl (Sum.inl A₀, f₀ :: σ) :: post) =
            pendingCount (G := G) pre + pendingCount (G := G) post := by
          rw [pendingCount_append]; rfl
        rw [hpre_c, hpre_p] at hcnt
        calc formCounterCount pre + c₀ + formCounterCount post
            = (formCounterCount pre + formCounterCount post) + c₀ := by abel
          _ = n + (pendingCount (G := G) pre + pendingCount (G := G) post) + c₀ := by rw [hcnt]
          _ = n + c₀ + (pendingCount (G := G) pre + pendingCount (G := G) post) := by abel
      · have hst := CounterIndexedGrammar.Step.pop (G := G) (pre := projToCForm (G := G) pre)
          (post := projToCForm (G := G) post) (σ := σ) (n := n) htrG
        have heq1 : projToCForm (G := G) (pre ++ Sum.inl (Sum.inl A₀, f₀ :: σ) :: post) =
            projToCForm (G := G) pre ++ Sum.inl (A₀, f₀ :: σ) :: projToCForm (G := G) post := by
          rw [projToCForm_append, projToCForm_cons_inl_inl]
        have heq2 : projToCForm (G := G) (pre ++ attachIdx σ (counterPrefix c₀ ++
            liftRhsToC Sum.inl rhs₀) ++ post) =
            projToCForm (G := G) pre ++ attachIdx σ rhs₀ ++ projToCForm (G := G) post := by
          simp only [projToCForm_append, attachIdx_append, projToCForm_attachIdx_counterPrefix,
            projToCForm_attachIdx_liftRhs, List.nil_append]
        rw [heq1] at hder
        rw [heq2]
        exact hder.trans (.single hst)
  have hsplit_proj : ∀ {s' : IndexedForm (V ⊕ PushRuleId G) I (α ⊕ Fin k)}
      {pre post : IndexedForm V I α} {x : V × List I},
      (∀ z ∈ s', match z with | Sum.inl (Sum.inr _, _) => False | _ => True) →
      projToCForm (G := G) s' = pre ++ Sum.inl x :: post →
      ∃ pre' post' : IndexedForm (V ⊕ PushRuleId G) I (α ⊕ Fin k),
        s' = pre' ++ Sum.inl (Sum.inl x.1, x.2) :: post' ∧
        projToCForm (G := G) pre' = pre ∧ projToCForm (G := G) post' = post := by
    intro s'
    induction s' with
    | nil => intro pre post x _ h; simp [projToCForm] at h
    | cons z s' ih =>
      intro pre post x hno h
      have hno_tl : ∀ y ∈ s', match y with | Sum.inl (Sum.inr _, _) => False | _ => True :=
        fun y hy => hno y (List.mem_cons_of_mem _ hy)
      have hno_hd := hno z List.mem_cons_self
      cases z with
      | inr b =>
        cases b with
        | inr i =>
          rw [projToCForm_cons_inr_inr] at h
          obtain ⟨pre', post', rfl, hpre, hpost⟩ := ih hno_tl h
          exact ⟨Sum.inr (Sum.inr i) :: pre', post', rfl,
            by rw [projToCForm_cons_inr_inr, hpre], hpost⟩
        | inl a =>
          rw [projToCForm_cons_inr_inl] at h
          cases pre with
          | nil => cases h
          | cons y pre₀ =>
            injection h with hya htl; subst hya
            obtain ⟨pre', post', rfl, hpre, hpost⟩ := ih hno_tl htl
            exact ⟨Sum.inr (Sum.inl a) :: pre', post', rfl,
              by rw [projToCForm_cons_inr_inl, hpre], hpost⟩
      | inl p =>
        rcases p with ⟨A | r, σ⟩
        · rw [projToCForm_cons_inl_inl] at h
          cases pre with
          | nil =>
            injection h with hxp htl; injection hxp with hxp; subst hxp
            exact ⟨[], s', rfl, rfl, htl⟩
          | cons y pre₀ =>
            injection h with hy htl; subst hy
            obtain ⟨pre', post', rfl, hpre, hpost⟩ := ih hno_tl htl
            exact ⟨Sum.inl (Sum.inl A, σ) :: pre', post', rfl,
              by rw [projToCForm_cons_inl_inl, hpre], hpost⟩
        · exact False.elim hno_hd
  have hcomp : ∀ {x : IndexedForm V I α × (Fin k → ℕ)},
      G.Derives ([Sum.inl (G.start, [])], 0) x →
      ∃ s' : IndexedForm (V ⊕ PushRuleId G) I (α ⊕ Fin k),
        projToCForm (G := G) s' = x.1 ∧ formCounterCount s' = x.2 ∧
        (∀ z ∈ s', match z with | Sum.inl (Sum.inr _, _) => False | _ => True) ∧
        G1.Derives [Sum.inl (G1.start, [])] s' := by
    intro x hd
    refine hd.tail_induction_on
      (P := fun y => ∃ s' : IndexedForm (V ⊕ PushRuleId G) I (α ⊕ Fin k),
        projToCForm (G := G) s' = y.1 ∧ formCounterCount s' = y.2 ∧
        (∀ z ∈ s', match z with | Sum.inl (Sum.inr _, _) => False | _ => True) ∧
        G1.Derives [Sum.inl (G1.start, [])] s')
      ⟨[Sum.inl (G1.start, [])], by rw [counterIGToIG_start]; rfl, formCounterCount_singleton_inl _,
        fun z hz => by rw [List.mem_singleton] at hz; subst hz; rw [counterIGToIG_start]; trivial,
        .refl _⟩ ?_
    intro y z _ hs ⟨s₁', hproj, hcnt, hno, hder⟩
    have hno_cp : ∀ (σ : List I) (c : Fin k → ℕ)
        (z : ((V ⊕ PushRuleId G) × List I) ⊕ (α ⊕ Fin k)),
        z ∈ attachIdx σ (counterPrefix c) →
        match z with | Sum.inl (Sum.inr _, _) => False | _ => True := by
      intro σ c z hz
      rw [mem_attachIdx_iff] at hz
      simp only [counterPrefix, List.mem_flatMap, List.mem_replicate] at hz
      rcases hz with ⟨_, ⟨_, _, _, rfl⟩, rfl⟩; trivial
    have hno_lift : ∀ (σ : List I) (rhs : List (V ⊕ α))
        (z : ((V ⊕ PushRuleId G) × List I) ⊕ (α ⊕ Fin k)),
        z ∈ attachIdx σ (liftRhsToC Sum.inl rhs) →
        match z with | Sum.inl (Sum.inr _, _) => False | _ => True := by
      intro σ rhs z hz
      rw [mem_attachIdx_iff] at hz
      simp only [liftRhsToC, List.mem_map] at hz
      rcases hz with ⟨_, ⟨y, _, rfl⟩, rfl⟩
      cases y <;> trivial
    cases hs with
    | @copy pre post A σ rhs c n htr =>
      obtain ⟨pre', post', rfl, hpre, hpost⟩ := hsplit_proj hno hproj
      have htr' : (Sum.inl A, counterPrefix c ++ liftRhsToC Sum.inl rhs) ∈ G1.copyRules :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(A, rhs, c), htr, rfl⟩)
      have hst := IndexedGrammar.Step.copy (G := G1) (pre := pre') (post := post') (σ := σ) htr'
      refine ⟨pre' ++ attachIdx σ (counterPrefix c ++ liftRhsToC Sum.inl rhs) ++ post',
        ?_, ?_, ?_, hder.trans (.single hst)⟩
      · simp only [projToCForm_append, attachIdx_append, projToCForm_attachIdx_counterPrefix,
          projToCForm_attachIdx_liftRhs, List.nil_append, hpre, hpost]
      · rw [formCounterCount_append, formCounterCount_append, attachIdx_append,
          formCounterCount_append, formCounterCount_attachIdx, formCounterCount_attachIdx_liftRhs,
          add_zero]
        have hcp : rhsCounterCount (counterPrefix (V' := V ⊕ PushRuleId G) (α := α) c) = c := by
          ext j; exact counterPrefix_count c j
        rw [hcp]
        have hpre_c : formCounterCount (pre' ++ Sum.inl (Sum.inl A, σ) :: post') =
            formCounterCount pre' + formCounterCount post' := by
          rw [formCounterCount_append, formCounterCount_cons_inl]
        rw [hpre_c] at hcnt
        calc formCounterCount pre' + c + formCounterCount post'
            = formCounterCount pre' + formCounterCount post' + c := by abel
          _ = n + c := by rw [hcnt]
      · intro z hz
        simp only [List.mem_append, attachIdx_append] at hz
        rcases hz with (h | (h | h)) | h
        · exact hno z (by simp [h])
        · exact hno_cp σ c z h
        · exact hno_lift σ rhs z h
        · exact hno z (by simp [h])
    | @push pre post A B f σ c n htr =>
      obtain ⟨pre', post', rfl, hpre, hpost⟩ := hsplit_proj hno hproj
      let rr : PushRuleId G := ⟨(A, B, f, c), htr⟩
      have htr1 : (Sum.inl A, counterPrefix c ++ [Sum.inl (Sum.inr rr)]) ∈ G1.copyRules :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨rr, Finset.mem_attach _ _, rfl⟩)
      have htr2 : (Sum.inr rr, Sum.inl B, f) ∈ G1.pushRules :=
        Finset.mem_image.mpr ⟨rr, Finset.mem_attach _ _, rfl⟩
      have hst1 := IndexedGrammar.Step.copy (G := G1) (pre := pre') (post := post') (σ := σ) htr1
      have hst2 := IndexedGrammar.Step.push (G := G1)
        (pre := pre' ++ attachIdx σ (counterPrefix c)) (post := post') (σ := σ) htr2
      have hd12 : G1.Derives (pre' ++ Sum.inl (Sum.inl A, σ) :: post')
          (pre' ++ attachIdx σ (counterPrefix c) ++ Sum.inl (Sum.inl B, f :: σ) :: post') :=
        (IndexedGrammar.Derives.single (by simpa [attachIdx_append,
          List.append_assoc] using hst1)).trans
          (.single (by simpa [List.append_assoc] using hst2))
      refine ⟨pre' ++ attachIdx σ (counterPrefix c) ++ Sum.inl (Sum.inl B, f :: σ) :: post',
        ?_, ?_, ?_, hder.trans hd12⟩
      · simp only [projToCForm_append, projToCForm_cons_inl_inl,
          projToCForm_attachIdx_counterPrefix, List.append_nil, hpre, hpost]
      · rw [formCounterCount_append, formCounterCount_append, formCounterCount_attachIdx,
          formCounterCount_cons_inl]
        have hcp : rhsCounterCount (counterPrefix (V' := V ⊕ PushRuleId G) (α := α) c) = c := by
          ext j; exact counterPrefix_count c j
        rw [hcp]
        have hpre_c : formCounterCount (pre' ++ Sum.inl (Sum.inl A, σ) :: post') =
            formCounterCount pre' + formCounterCount post' := by
          rw [formCounterCount_append, formCounterCount_cons_inl]
        rw [hpre_c] at hcnt
        calc formCounterCount pre' + c + formCounterCount post'
            = formCounterCount pre' + formCounterCount post' + c := by abel
          _ = n + c := by rw [hcnt]
      · intro z hz
        simp only [List.mem_append, List.mem_cons] at hz
        rcases hz with (h | h) | rfl | h
        · exact hno z (by simp [h])
        · exact hno_cp σ c z h
        · trivial
        · exact hno z (by simp [h])
    | @pop pre post A f σ rhs c n htr =>
      obtain ⟨pre', post', rfl, hpre, hpost⟩ := hsplit_proj hno hproj
      have htr' : (Sum.inl A, f, counterPrefix c ++ liftRhsToC Sum.inl rhs) ∈ G1.popRules :=
        Finset.mem_image.mpr ⟨(A, f, rhs, c), htr, rfl⟩
      have hst := IndexedGrammar.Step.pop (G := G1) (pre := pre') (post := post') (σ := σ) htr'
      refine ⟨pre' ++ attachIdx σ (counterPrefix c ++ liftRhsToC Sum.inl rhs) ++ post',
        ?_, ?_, ?_, hder.trans (.single hst)⟩
      · simp only [projToCForm_append, attachIdx_append, projToCForm_attachIdx_counterPrefix,
          projToCForm_attachIdx_liftRhs, List.nil_append, hpre, hpost]
      · rw [formCounterCount_append, formCounterCount_append, attachIdx_append,
          formCounterCount_append, formCounterCount_attachIdx, formCounterCount_attachIdx_liftRhs,
          add_zero]
        have hcp : rhsCounterCount (counterPrefix (V' := V ⊕ PushRuleId G) (α := α) c) = c := by
          ext j; exact counterPrefix_count c j
        rw [hcp]
        have hpre_c : formCounterCount (pre' ++ Sum.inl (Sum.inl A, f :: σ) :: post') =
            formCounterCount pre' + formCounterCount post' := by
          rw [formCounterCount_append, formCounterCount_cons_inl]
        rw [hpre_c] at hcnt
        calc formCounterCount pre' + c + formCounterCount post'
            = formCounterCount pre' + formCounterCount post' + c := by abel
          _ = n + c := by rw [hcnt]
      · intro z hz
        simp only [List.mem_append, attachIdx_append] at hz
        rcases hz with (h | (h | h)) | h
        · exact hno z (by simp [h])
        · exact hno_cp σ c z h
        · exact hno_lift σ rhs z h
        · exact hno z (by simp [h])
  have heq_map_inr : ∀ {s : IndexedForm (V ⊕ PushRuleId G) I (α ⊕ Fin k)}, formVars s = 0 →
      ∃ w : List (α ⊕ Fin k), s = w.map Sum.inr := by
    intro s; induction s with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons x s ih =>
      cases x with
      | inl _ => intro h0; simp at h0
      | inr a => intro h0; simp only [formVars_cons_inr] at h0
                 obtain ⟨w, rfl⟩ := ih h0; exact ⟨a :: w, rfl⟩
  ext u
  rw [CounterIndexedGrammar.mem_lang, Language.mem_image]
  constructor
  · rintro ⟨n, hbal, hd⟩
    obtain ⟨s', hproj, hcnt, _, hder⟩ := hcomp hd
    have hfv0 : formVars s' = 0 := by
      have := formVars_projToCForm (G := G) s'
      rw [hproj, formVars_map_inr] at this
      exact this.symm
    obtain ⟨w, rfl⟩ := heq_map_inr hfv0
    rw [projToCForm_map_inr] at hproj
    rw [formCounterCount_map_inr] at hcnt
    have hu : eraseRightHom α (Fin k) w = u :=
      List.map_injective_iff.mpr Sum.inr_injective hproj
    refine ⟨w, ⟨IndexedGrammar.mem_lang.mpr hder, fun i j => ?_⟩, hu⟩
    dsimp only at hcnt
    have := hbal i j; rw [← hcnt] at this; exact this
  · rintro ⟨w, ⟨hw1, hbal⟩, rfl⟩
    obtain ⟨n, hcnt, hder⟩ := hsound (IndexedGrammar.mem_lang.mp hw1)
    rw [projToCForm_map_inr] at hder
    rw [formCounterCount_map_inr, hpend_inr, add_zero] at hcnt
    refine ⟨n, fun i j => ?_, hder⟩
    rw [← hcnt]; exact hbal i j

/-! ### Section 6 Main Theorems (`lem1`, `cor1`, `lem2`, `thm1`, `thm2`, `thm3` & Corollaries) -/

/-- **Lemma `lem1` (`main.tex:1006`)**: if `L₁ ∈ ILIN` and `L₂ ∈ NCM`, then `L₁ ⊓ L₂ ∈ ILIN_c`. -/
theorem lemma_lem1 {α : Type} [Finite α] {L₁ L₂ : Language α}
    (h₁ : L₁ ∈ ilinFamily.mem α) (h₂ : L₂ ∈ ncmFamily.mem α) :
    L₁ ⊓ L₂ ∈ ilinC_Family.mem α := by
  obtain ⟨k, hk, R, hR, hL₂⟩ := lemma_lem0_ncm h₂
  have hpre : L₁.preimage (eraseRightHom α (Fin k)) ∈ ilinFamily.mem (α ⊕ Fin k) :=
    isFullTrio_ilinFamily.invHom h₁ (eraseRightHom α (Fin k))
  have h3 : L₁.preimage (eraseRightHom α (Fin k)) ⊓ R ∈ ilinFamily.mem (α ⊕ Fin k) :=
    isFullTrio_ilinFamily.interReg hpre hR
  rcases mem_ilinFamily_iff.mp h3 with ⟨V, I, hV, hI, G₃, hlin, hG₃⟩
  refine mem_ilinC_Family_iff.mpr
    ⟨V, I, hV, hI, k, hk, counterIGOfErasure G₃, counterIGOfErasure_isLinear hlin, ?_⟩
  rw [counterIGOfErasure_lang, hG₃, hL₂]
  ext u
  change u ∈ Set.image (eraseRightHom α (Fin k))
      { w | w ∈ L₁.preimage (eraseRightHom α (Fin k)) ⊓ R ∧
        ∀ i j : Fin k, parikh w (Sum.inr i) = parikh w (Sum.inr j) } ↔
    u ∈ L₁ ∧ u ∈ Set.image (eraseRightHom α (Fin k))
      { w | w ∈ R ∧ ∀ i j : Fin k, parikh w (Sum.inr i) = parikh w (Sum.inr j) }
  simp only [Set.mem_image, Set.mem_ofPred_eq, Language.mem_inf, Language.mem_preimage]
  constructor
  · rintro ⟨w, ⟨⟨hu1, hwR⟩, hbal⟩, rfl⟩
    exact ⟨hu1, w, ⟨hwR, hbal⟩, rfl⟩
  · rintro ⟨hu1, w, ⟨hwR, hbal⟩, rfl⟩
    exact ⟨w, ⟨⟨hu1, hwR⟩, hbal⟩, rfl⟩

/-- **Corollary `cor1` (`main.tex:1031`)**: if `h` is a homomorphism, `L₁ ∈ ILIN`, and `L₂ ∈ NCM`,
then `(L₁ ⊓ L₂).image h ∈ ILIN_c`. -/
theorem cor1_ilinC {α β : Type} [Finite α] [Finite β] {L₁ L₂ : Language α}
    (h : Language.Hom α β) (h₁ : L₁ ∈ ilinFamily.mem α) (h₂ : L₂ ∈ ncmFamily.mem α) :
    (L₁ ⊓ L₂).image h ∈ ilinC_Family.mem β :=
  ilinC_Family_hom (lemma_lem1 h₁ h₂) h

/-- **Lemma `lem2` (`main.tex:1038`)**: if `L ∈ ILIN_c`, then `L = (L₁ ⊓ L₂).image h` for some
finite alphabet `β`, homomorphism `h : Language.Hom β α`, `L₁ ∈ ILIN`, and `L₂ ∈ NCM`. -/
theorem lemma_lem2 {α : Type} [Finite α] {L : Language α}
    (hL : L ∈ ilinC_Family.mem α) :
    ∃ (β : Type) (_ : Finite β) (h : Language.Hom β α) (L₁ L₂ : Language β),
      L₁ ∈ ilinFamily.mem β ∧ L₂ ∈ ncmFamily.mem β ∧ L = (L₁ ⊓ L₂).image h := by
  rcases mem_ilinC_Family_iff.mp hL with ⟨V, I, hV, hI, k, _, G, hlin, rfl⟩
  refine ⟨α ⊕ Fin k, inferInstance, eraseRightHom α (Fin k), (counterIGToIG G).lang,
    { w | ∀ i j : Fin k, parikh w (Sum.inr i) = parikh w (Sum.inr j) },
    mem_ilinFamily_iff.mpr
      ⟨V ⊕ PushRuleId G, I, inferInstance, hI, counterIGToIG G,
        counterIGToIG_isLinear hlin, rfl⟩,
    eqAllCounts_mem_ncmFamily α k, ?_⟩
  exact counterIGToIG_lang G

/-- **Proposition `thm1` (`main.tex:1064`)**: `L ∈ ILIN_c` if and only if there exist a finite
alphabet `β`, a homomorphism `h`, `L₁ ∈ ILIN`, and `L₂ ∈ NCM` such that `L = (L₁ ⊓ L₂).image h`. -/
theorem prop_thm1 {α : Type} [Finite α] {L : Language α} :
    L ∈ ilinC_Family.mem α ↔
      ∃ (β : Type) (_ : Finite β) (h : Language.Hom β α) (L₁ L₂ : Language β),
        L₁ ∈ ilinFamily.mem β ∧ L₂ ∈ ncmFamily.mem β ∧ L = (L₁ ⊓ L₂).image h :=
  ⟨lemma_lem2, fun ⟨_, _, h, _, _, h₁, h₂, hEq⟩ => hEq ▸ cor1_ilinC h h₁ h₂⟩

/-- `ILIN_c ≤ F̂_NCM(ILIN)` (`main.tex:1076`). -/
theorem ilinC_Family_le_aflNcmClosure_ilinFamily : ilinC_Family ≤ aflNcmClosure ilinFamily := by
  intro α _ L hL
  obtain ⟨β, _, h, L₁, L₂, h₁, h₂, rfl⟩ := prop_thm1.mp hL
  have h1' : L₁ ∈ (aflNcmClosure ilinFamily).mem β := le_aflNcmClosure ilinFamily β h₁
  have hinter : L₁ ⊓ L₂ ∈ (aflNcmClosure ilinFamily).mem β := aflNcmClosure_inter_ncm h1' h₂
  exact isHomClosed_iff.mp (isFullAFL_aflNcmClosure ilinFamily).hom hinter h

/-- **Corollary (`main.tex:1078`)**: Every language in `ILIN_c` is effectively semilinear, with
decidable emptiness, membership (`IsRecursive`), and infiniteness problems; moreover
`ILIN_c < recursiveFamily`. -/
theorem cor_ilinC_effective_decidable :
    IsSemilinearFamily ilinC_Family ∧
    (∀ (d : ℕ) (L : Language (Fin d)), L ∈ ilinC_Family.mem (Fin d) →
      (∃ f : RawDFA → RawSL, Computable f ∧
        (∀ D : RawDFA,
          SemilinearRep.eval (rawSLToRep d (f D)) = parikhImage (L ⊓ D.lang d)) ∧
        (∀ D : RawDFA, rawSLIsEmpty (f D) = true ↔ L ⊓ D.lang d = 0) ∧
        (∀ D : RawDFA, rawSLIsInfinite d (f D) = true ↔ (L ⊓ D.lang d).Infinite)) ∧
      IsRecursive L) ∧
    ilinC_Family < recursiveFamily := by
  have hle_eff : ilinC_Family ≤ effWeakCodingSemilinearFamily :=
    le_trans ilinC_Family_le_aflNcmClosure_ilinFamily
      aflNcmClosure_ilinFamily_le_effWeakCodingSemilinearFamily
  refine ⟨?_, ?_, lt_of_le_of_lt hle_eff effWeakCodingSemilinearFamily_lt_recursiveFamily⟩
  · have hsemi := (prop_fullAFLClosed isSemilinearFamily_ilinFamily isFullTrio_ilinFamily).1
    rw [isSemilinearFamily_iff] at hsemi ⊢
    exact fun α _ L hL => hsemi α L (ilinC_Family_le_aflNcmClosure_ilinFamily α hL)
  · intro d L hL
    exact effective_decidable_of_isEffWeakCodingSemilinear
      (mem_effWeakCodingSemilinearFamily_iff.mp (hle_eff (Fin d) hL))

/-- **Proposition `thm2` (`main.tex:1110`)**: `IRLIN_c = NPCM`. -/
theorem prop_thm2 : irlinC_Family = npcmFamily := by
  apply le_antisymm
  · intro α _ L hL
    rcases mem_irlinC_Family_iff.mp hL with ⟨V, I, hV, hI, k, _, G, hrl, rfl⟩
    have hL1_irlin : (counterIGToIG G).lang ∈ irlinFamily.mem (α ⊕ Fin k) :=
      mem_irlinFamily_iff.mpr
        ⟨V ⊕ PushRuleId G, I, inferInstance, hI, counterIGToIG G,
          counterIGToIG_isRightLinear hrl, rfl⟩
    have hL1_npda : (counterIGToIG G).lang ∈ npdaFamily.mem (α ⊕ Fin k) := by
      rw [← cflFamily_eq_npdaFamily, ← irlinFamily_eq_cflFamily]
      exact hL1_irlin
    have hL2_ncm : ({ w : List (α ⊕ Fin k) |
        ∀ i j : Fin k, parikh w (Sum.inr i) = parikh w (Sum.inr j) } :
        Language (α ⊕ Fin k)) ∈ ncmFamily.mem (α ⊕ Fin k) :=
      eqAllCounts_mem_ncmFamily α k
    have hinter : (counterIGToIG G).lang ⊓
        { w : List (α ⊕ Fin k) |
          ∀ i j : Fin k, parikh w (Sum.inr i) = parikh w (Sum.inr j) } ∈
        npcmFamily.mem (α ⊕ Fin k) :=
      npda_inter_ncm_mem_npcmFamily hL1_npda hL2_ncm
    rw [counterIGToIG_lang G]
    exact npcm_image_eraseRightHom hinter
  · intro α _ L hL
    obtain ⟨k, hk, L₁, hL₁_npda, rfl⟩ := lemma_lem0_npcm hL
    have hL₁_irlin : L₁ ∈ irlinFamily.mem (α ⊕ Fin k) := by
      rw [irlinFamily_eq_cflFamily, cflFamily_eq_npdaFamily]
      exact hL₁_npda
    rcases mem_irlinFamily_iff.mp hL₁_irlin with ⟨V, I, hV, hI, G₁, hrl, hG₁⟩
    refine mem_irlinC_Family_iff.mpr
      ⟨V, I, hV, hI, k, hk, counterIGOfErasure G₁, counterIGOfErasure_isRightLinear hrl, ?_⟩
    rw [counterIGOfErasure_lang, hG₁]

/-- **Proposition `thm3` (`main.tex:1192`)**: `L ∈ UFIN_c` if and only if there exist a finite
alphabet `β`, a homomorphism `h`, `L₁ ∈ UFIN`, and `L₂ ∈ NCM` such that `L = (L₁ ⊓ L₂).image h`. -/
theorem prop_thm3 {α : Type} [Finite α] {L : Language α} :
    L ∈ ufinC_Family.mem α ↔
      ∃ (β : Type) (_ : Finite β) (h : Language.Hom β α) (L₁ L₂ : Language β),
        L₁ ∈ ufinFamily.mem β ∧ L₂ ∈ ncmFamily.mem β ∧ L = (L₁ ⊓ L₂).image h := by
  constructor
  · intro hL
    rcases mem_ufinC_Family_iff.mp hL with ⟨V, I, hV, hI, k, _, G, huf, rfl⟩
    rcases IndexedGrammar.isUncontrolledFiniteIndex_iff.mp
        (CounterIndexedGrammar.isUncontrolledFiniteIndex_iff.mp huf) with ⟨r, hu⟩
    refine ⟨α ⊕ Fin k, inferInstance, eraseRightHom α (Fin k), (counterIGToIG G).lang,
      { w | ∀ i j : Fin k, parikh w (Sum.inr i) = parikh w (Sum.inr j) },
      mem_ufinFamily_iff.mpr
        ⟨V ⊕ PushRuleId G, I, inferInstance, hI, counterIGToIG G,
          IndexedGrammar.isUncontrolledFiniteIndex_iff.mpr
            ⟨r, counterIGToIG_isUncontrolledIndex
              (CounterIndexedGrammar.isUncontrolledIndex_iff.mpr hu)⟩, rfl⟩,
      eqAllCounts_mem_ncmFamily α k, ?_⟩
    exact counterIGToIG_lang G
  · rintro ⟨β, _, h, L₁, L₂, h₁, h₂, rfl⟩
    obtain ⟨k, hk, R, hR, hL₂⟩ := lemma_lem0_ncm h₂
    have hpre : L₁.preimage (eraseRightHom β (Fin k)) ∈ ufinFamily.mem (β ⊕ Fin k) :=
      isFullTrio_ufinFamily.invHom h₁ (eraseRightHom β (Fin k))
    have h3 : L₁.preimage (eraseRightHom β (Fin k)) ⊓ R ∈ ufinFamily.mem (β ⊕ Fin k) :=
      isFullTrio_ufinFamily.interReg hpre hR
    rcases mem_ufinFamily_iff.mp h3 with ⟨V, I, hV, hI, G₃, huf, hG₃⟩
    rcases IndexedGrammar.isUncontrolledFiniteIndex_iff.mp huf with ⟨r, hu⟩
    have hinter_ufinC : L₁ ⊓ L₂ ∈ ufinC_Family.mem β := by
      refine mem_ufinC_Family_iff.mpr
        ⟨V, I, hV, hI, k, hk, counterIGOfErasure G₃,
          CounterIndexedGrammar.isUncontrolledFiniteIndex_iff.mpr
            (IndexedGrammar.isUncontrolledFiniteIndex_iff.mpr
              ⟨r, CounterIndexedGrammar.isUncontrolledIndex_iff.mp
                (counterIGOfErasure_isUncontrolledIndex hu)⟩), ?_⟩
      rw [counterIGOfErasure_lang, hG₃, hL₂]
      ext u
      change u ∈ Set.image (eraseRightHom β (Fin k))
          { w | w ∈ L₁.preimage (eraseRightHom β (Fin k)) ⊓ R ∧
            ∀ i j : Fin k, parikh w (Sum.inr i) = parikh w (Sum.inr j) } ↔
        u ∈ L₁ ∧ u ∈ Set.image (eraseRightHom β (Fin k))
          { w | w ∈ R ∧ ∀ i j : Fin k, parikh w (Sum.inr i) = parikh w (Sum.inr j) }
      simp only [Set.mem_image, Set.mem_ofPred_eq, Language.mem_inf, Language.mem_preimage]
      constructor
      · rintro ⟨w, ⟨⟨hu1, hwR⟩, hbal⟩, rfl⟩; exact ⟨hu1, w, ⟨hwR, hbal⟩, rfl⟩
      · rintro ⟨hu1, w, ⟨hwR, hbal⟩, rfl⟩; exact ⟨w, ⟨⟨hu1, hwR⟩, hbal⟩, rfl⟩
    exact ufinC_Family_hom hinter_ufinC h

/-- `UFIN_c ≤ F̂_NCM(UFIN)` (`main.tex:1202`). -/
theorem ufinC_Family_le_aflNcmClosure_ufinFamily : ufinC_Family ≤ aflNcmClosure ufinFamily := by
  intro α _ L hL
  obtain ⟨β, _, h, L₁, L₂, h₁, h₂, rfl⟩ := prop_thm3.mp hL
  have h1' : L₁ ∈ (aflNcmClosure ufinFamily).mem β := le_aflNcmClosure ufinFamily β h₁
  have hinter : L₁ ⊓ L₂ ∈ (aflNcmClosure ufinFamily).mem β := aflNcmClosure_inter_ncm h1' h₂
  exact isHomClosed_iff.mp (isFullAFL_aflNcmClosure ufinFamily).hom hinter h

/-- **Corollary (`main.tex:1203`)**: `UFIN_c` is effectively semilinear, with decidable emptiness,
membership (`IsRecursive`), and infiniteness problems; moreover `UFIN_c < recursiveFamily`. -/
theorem cor_ufinC_effective_decidable :
    IsSemilinearFamily ufinC_Family ∧
    (∀ (d : ℕ) (L : Language (Fin d)), L ∈ ufinC_Family.mem (Fin d) →
      (∃ f : RawDFA → RawSL, Computable f ∧
        (∀ D : RawDFA,
          SemilinearRep.eval (rawSLToRep d (f D)) = parikhImage (L ⊓ D.lang d)) ∧
        (∀ D : RawDFA, rawSLIsEmpty (f D) = true ↔ L ⊓ D.lang d = 0) ∧
        (∀ D : RawDFA, rawSLIsInfinite d (f D) = true ↔ (L ⊓ D.lang d).Infinite)) ∧
      IsRecursive L) ∧
    ufinC_Family < recursiveFamily := by
  have hle_eff : ufinC_Family ≤ effWeakCodingSemilinearFamily :=
    le_trans ufinC_Family_le_aflNcmClosure_ufinFamily
      aflNcmClosure_ufinFamily_le_effWeakCodingSemilinearFamily
  refine ⟨?_, ?_, lt_of_le_of_lt hle_eff effWeakCodingSemilinearFamily_lt_recursiveFamily⟩
  · have hsemi := (prop_fullAFLClosed isSemilinearFamily_ufinFamily isFullTrio_ufinFamily).1
    rw [isSemilinearFamily_iff] at hsemi ⊢
    exact fun α _ L hL => hsemi α L (ufinC_Family_le_aflNcmClosure_ufinFamily α hL)
  · intro d L hL
    exact effective_decidable_of_isEffWeakCodingSemilinear
      (mem_effWeakCodingSemilinearFamily_iff.mp (hle_eff (Fin d) hL))

end Papers.arxiv_2212_01301
