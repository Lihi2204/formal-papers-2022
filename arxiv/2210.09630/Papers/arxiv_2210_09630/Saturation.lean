module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Completeness of Tableau
   Calculi for Two-Dimensional Hybrid Logics", arXiv:2210.09630,
   https://arxiv.org/abs/2210.09630, DOI: https://doi.org/10.1093/logcom/exae018. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Countable
public import Papers.arxiv_2210_09630.Tableau

/-!
# Two-Dimensional Hybrid Product Logic: Quasi-Subformulas, Invariants, and Saturation

This module develops the entry-set infrastructure, structural tableau invariants, and
saturation predicate for two-dimensional hybrid product logic (HPL), hybrid dependent product
logic (HdPL), $\mathbf{TAB}+Dec$, and the repaired decreasing-frame calculus
$\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$:
- Entry-set formulas, openness, and nominal sets
  (`Papers.«arxiv-2210.09630».HplFormula.EntrySetHasFormula`,
  `Papers.«arxiv-2210.09630».HplFormula.IsOpenEntrySet`,
  `Papers.«arxiv-2210.09630».HplFormula.branchSetNoms1`,
  `Papers.«arxiv-2210.09630».HplFormula.branchSetNoms2`), including countability of branch
  nominals along any path without `[Countable]` assumptions on vocabularies.
- Joint structural tableau invariants for derivations rooted at `@_i₀ @_a₀ r`: the
  quasi-subformula / accessibility dichotomy (`Lemmas 5.2` and `6.6`), containment of right
  nominals in `r` (`Lemma 5.5`), absence of accessibility-tagged nominal equalities
  (`Papers.«arxiv-2210.09630».HplFormula.NoAccNom`), forced `isAcc = true` on `@_i ◇₁k` entries,
  and root persistence.
- Faithfully aligned branch saturation (`Papers.«arxiv-2210.09630».HplFormula.IsSaturated`) across
  all four calculi, projection helpers, admissible saturation closures (`box1`, `box2`, `box2d`,
  `or`, `imp`), and the expanded-diamond witness invariant
  (`Papers.«arxiv-2210.09630».HplFormula.ExpandedDiaInv`).

## Main declarations

- `Papers.«arxiv-2210.09630».HplFormula.EntrySetHasFormula`,
  `Papers.«arxiv-2210.09630».HplFormula.IsOpenEntrySet`,
  `Papers.«arxiv-2210.09630».HplFormula.branchSetNoms1`,
  `Papers.«arxiv-2210.09630».HplFormula.branchSetNoms2`,
  `Papers.«arxiv-2210.09630».HplFormula.branchSetNoms1_branchSet_countable`,
  `Papers.«arxiv-2210.09630».HplFormula.branchSetNoms2_branchSet_countable`.
- `Papers.«arxiv-2210.09630».HplFormula.isAcc_false_or_dia_of_mem_branchSet`,
  `Papers.«arxiv-2210.09630».HplFormula.isAcc_true_of_mem_branchSet_at1_dia1`,
  `Papers.«arxiv-2210.09630».HplFormula.isQuasiSubformula_of_mem_branchFormulas_hpl`,
  `Papers.«arxiv-2210.09630».HplFormula.isQuasiSubformula_or_acc_dia2_of_mem_branchSet`,
  `Papers.«arxiv-2210.09630».HplFormula.mem_noms1_of_entrySetHasFormula_at1_nom1`,
  `Papers.«arxiv-2210.09630».HplFormula.mem_noms2_of_entrySetHasFormula_at2_nom2`,
  `Papers.«arxiv-2210.09630».HplFormula.NoAccNom`,
  `Papers.«arxiv-2210.09630».HplFormula.noAccNom_branchSet`,
  `Papers.«arxiv-2210.09630».HplFormula.root_mem_branchSet`.
- `Papers.«arxiv-2210.09630».HplFormula.IsSaturated`,
  `Papers.«arxiv-2210.09630».HplFormula.IsSaturated.box1`,
  `Papers.«arxiv-2210.09630».HplFormula.IsSaturated.box2`,
  `Papers.«arxiv-2210.09630».HplFormula.IsSaturated.box2d`,
  `Papers.«arxiv-2210.09630».HplFormula.IsSaturated.or`,
  `Papers.«arxiv-2210.09630».HplFormula.IsSaturated.imp`,
  `Papers.«arxiv-2210.09630».HplFormula.ExpandedDiaInv`,
  `Papers.«arxiv-2210.09630».HplFormula.expandedDiaInv_of_derivation`.

## Source correspondence

- `main.tex` (`\label{lemquasi}`, `\label{lemquasid}`):
  `Papers.«arxiv-2210.09630».HplFormula.isQuasiSubformula_of_mem_branchFormulas_hpl`,
  `Papers.«arxiv-2210.09630».HplFormula.isQuasiSubformula_or_acc_dia2_of_mem_branchSet`.
- `main.tex` (Lemma 5.5):
  `Papers.«arxiv-2210.09630».HplFormula.mem_noms1_of_entrySetHasFormula_at1_nom1`,
  `Papers.«arxiv-2210.09630».HplFormula.mem_noms1_of_entrySetHasFormula_at1_neg_nom1`,
  `Papers.«arxiv-2210.09630».HplFormula.mem_noms2_of_entrySetHasFormula_at2_nom2`,
  `Papers.«arxiv-2210.09630».HplFormula.mem_noms2_of_entrySetHasFormula_at2_neg_nom2`.
- `main.tex` (`\label{defsat}`, Subsection 6.3 (`\label{defsatd}`),
  and Subsection 6.4 (Definition 6.14)): `Papers.«arxiv-2210.09630».HplFormula.IsSaturated` and
  its projection and derived-rule lemmas.

## Formalization notes

- None in this module (the similarity/urfather and fair-scheduling notes are documented in
  `Papers/arxiv-2210.09630/Urfathers.lean` and `Papers/arxiv-2210.09630/FairTableau.lean`).
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2210_09630

namespace HplFormula

section EntrySetsAndBranchNominals

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Predicate asserting that some entry in `S` carries formula `φ`. -/
def EntrySetHasFormula (S : Set (TabEntry P N₁ N₂)) (φ : HplFormula P N₁ N₂) : Prop :=
  ∃ acc, ⟨φ, acc⟩ ∈ S

/-- Definitional expansion of `EntrySetHasFormula`. -/
lemma entrySetHasFormula_def (S : Set (TabEntry P N₁ N₂)) (φ : HplFormula P N₁ N₂) :
    EntrySetHasFormula S φ = (∃ acc, ⟨φ, acc⟩ ∈ S) := rfl

/-- Membership characterization for `EntrySetHasFormula`. -/
@[simp, grind =]
theorem entrySetHasFormula_iff {S : Set (TabEntry P N₁ N₂)} {φ : HplFormula P N₁ N₂} :
    EntrySetHasFormula S φ ↔ ∃ acc, ⟨φ, acc⟩ ∈ S := Iff.rfl

/-- Entry membership implies `EntrySetHasFormula`. -/
theorem EntrySetHasFormula.of_mem {S : Set (TabEntry P N₁ N₂)} {e : TabEntry P N₁ N₂}
    (he : e ∈ S) : EntrySetHasFormula S e.formula :=
  ⟨e.isAcc, he⟩

/-- Monotonicity of `EntrySetHasFormula` under set inclusion. -/
theorem EntrySetHasFormula.mono {S₁ S₂ : Set (TabEntry P N₁ N₂)} (h : S₁ ⊆ S₂)
    {φ : HplFormula P N₁ N₂} (hφ : EntrySetHasFormula S₁ φ) : EntrySetHasFormula S₂ φ :=
  let ⟨acc, hacc⟩ := hφ; ⟨acc, h hacc⟩

/-- Equivalence between `BranchFormulas T b` membership and `EntrySetHasFormula (BranchSet T b)`. -/
theorem branchFormulas_iff_entrySetHasFormula
    (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath) (φ : HplFormula P N₁ N₂) :
    φ ∈ BranchFormulas T b ↔ EntrySetHasFormula (BranchSet T b) φ :=
  mem_branchFormulas_iff T b φ

/-- Along a finite branch ending at `T p = some nd` in a derivation tableau,
`EntrySetHasFormula (BranchSet T (.finite p)) φ` matches `TabEntry.hasFormula nd.entries φ`. -/
theorem entrySetHasFormula_branchSet_finite_iff {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {p : List Bool} {nd : TableauNode P N₁ N₂} (hp : T p = some nd) {φ : HplFormula P N₁ N₂} :
    EntrySetHasFormula (BranchSet T (.finite p)) φ ↔ TabEntry.hasFormula nd.entries φ := by
  rw [← branchFormulas_iff_entrySetHasFormula, branchFormulas_finite_iff hT hp]

/-- Openness predicate for an entry set `S`, matching the negation of `IsClosedEntries`. -/
def IsOpenEntrySet (S : Set (TabEntry P N₁ N₂)) : Prop :=
  ¬ ((∃ i a φ,
        EntrySetHasFormula S (.at1 i (.at2 a φ)) ∧
          EntrySetHasFormula S (.at1 i (.at2 a (.neg φ)))) ∨
      (∃ i φ, EntrySetHasFormula S (.at1 i φ) ∧ EntrySetHasFormula S (.at1 i (.neg φ))) ∨
      (∃ a φ, EntrySetHasFormula S (.at2 a φ) ∧ EntrySetHasFormula S (.at2 a (.neg φ))))

/-- Definitional expansion of `IsOpenEntrySet`. -/
lemma isOpenEntrySet_def (S : Set (TabEntry P N₁ N₂)) :
    IsOpenEntrySet S =
      (¬ ((∃ i a φ,
          EntrySetHasFormula S (.at1 i (.at2 a φ)) ∧
            EntrySetHasFormula S (.at1 i (.at2 a (.neg φ)))) ∨
        (∃ i φ, EntrySetHasFormula S (.at1 i φ) ∧ EntrySetHasFormula S (.at1 i (.neg φ))) ∨
        (∃ a φ, EntrySetHasFormula S (.at2 a φ) ∧ EntrySetHasFormula S (.at2 a (.neg φ))))) := rfl

/-- Universal non-contradiction characterization of `IsOpenEntrySet`. -/
theorem isOpenEntrySet_iff {S : Set (TabEntry P N₁ N₂)} :
    IsOpenEntrySet S ↔
      (∀ i a φ, EntrySetHasFormula S (.at1 i (.at2 a φ)) →
        ¬ EntrySetHasFormula S (.at1 i (.at2 a (.neg φ)))) ∧
      (∀ i φ, EntrySetHasFormula S (.at1 i φ) → ¬ EntrySetHasFormula S (.at1 i (.neg φ))) ∧
      (∀ a φ, EntrySetHasFormula S (.at2 a φ) → ¬ EntrySetHasFormula S (.at2 a (.neg φ))) := by
  rw [isOpenEntrySet_def]; push Not; rfl

/-- Equivalence between `IsOpenEntrySet (BranchSet T b)` and `¬ IsClosedBranch T b`. -/
theorem isOpenEntrySet_branchSet_iff
    (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath) :
    IsOpenEntrySet (BranchSet T b) ↔ ¬ IsClosedBranch T b := by
  simp only [isOpenEntrySet_def, isClosedBranch_def, branchFormulas_iff_entrySetHasFormula]

/-- Set of first-dimension nominals occurring in entries of `S`. -/
def branchSetNoms1 (S : Set (TabEntry P N₁ N₂)) : Set N₁ :=
  { i | ∃ e ∈ S, i ∈ e.formula.noms1 }

/-- Definitional expansion of `branchSetNoms1`. -/
lemma branchSetNoms1_def (S : Set (TabEntry P N₁ N₂)) :
    branchSetNoms1 S = { i | ∃ e ∈ S, i ∈ e.formula.noms1 } := rfl

/-- Membership characterization for `branchSetNoms1`. -/
@[simp, grind =]
theorem mem_branchSetNoms1 {S : Set (TabEntry P N₁ N₂)} {i : N₁} :
    i ∈ branchSetNoms1 S ↔ ∃ e ∈ S, i ∈ e.formula.noms1 := Iff.rfl

/-- Along a finite branch ending at `T p = some nd` in a derivation tableau, `branchSetNoms1`
coincides with `branchNoms1 nd.entries`. -/
theorem branchSetNoms1_finite_eq {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {p : List Bool} {nd : TableauNode P N₁ N₂} (hp : T p = some nd) :
    branchSetNoms1 (BranchSet T (.finite p)) = branchNoms1 nd.entries := by
  ext i
  rw [mem_branchSetNoms1, branchSet_finite_eq hT hp, mem_branchNoms1]
  rfl

/-- Set of second-dimension nominals occurring in entries of `S`. -/
def branchSetNoms2 (S : Set (TabEntry P N₁ N₂)) : Set N₂ :=
  { a | ∃ e ∈ S, a ∈ e.formula.noms2 }

/-- Definitional expansion of `branchSetNoms2`. -/
lemma branchSetNoms2_def (S : Set (TabEntry P N₁ N₂)) :
    branchSetNoms2 S = { a | ∃ e ∈ S, a ∈ e.formula.noms2 } := rfl

/-- Membership characterization for `branchSetNoms2`. -/
@[simp, grind =]
theorem mem_branchSetNoms2 {S : Set (TabEntry P N₁ N₂)} {a : N₂} :
    a ∈ branchSetNoms2 S ↔ ∃ e ∈ S, a ∈ e.formula.noms2 := Iff.rfl

/-- Along a finite branch ending at `T p = some nd` in a derivation tableau, `branchSetNoms2`
coincides with `branchNoms2 nd.entries`. -/
theorem branchSetNoms2_finite_eq {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {p : List Bool} {nd : TableauNode P N₁ N₂} (hp : T p = some nd) :
    branchSetNoms2 (BranchSet T (.finite p)) = branchNoms2 nd.entries := by
  ext a
  rw [mem_branchSetNoms2, branchSet_finite_eq hT hp, mem_branchNoms2]
  rfl

private lemma branchSet_node_noms_countable {α : Type*}
    (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath)
    (proj : List (TabEntry P N₁ N₂) → Set α) (hfin : ∀ l, (proj l).Finite)
    (fmem : TabEntry P N₁ N₂ → Set α)
    (hproj : ∀ {l x e}, e ∈ l → x ∈ fmem e → x ∈ proj l) :
    { x | ∃ e ∈ BranchSet T b, x ∈ fmem e }.Countable := by
  cases b with
  | finite p =>
    have hcnt : (⋃ k : Fin (p.length + 1),
        match T (p.take k.1) with | some nd => proj nd.entries | none => ∅).Countable :=
      Set.countable_iUnion fun k ↦ by
        cases T (p.take k.1) with
        | none => exact Set.countable_empty
        | some nd => exact (hfin nd.entries).countable
    refine hcnt.mono ?_
    rintro x ⟨e, he, hx⟩
    rcases (mem_branchSet_finite T p e).mp he with ⟨q, ⟨t, rfl⟩, nd, hq, he⟩
    refine Set.mem_iUnion.mpr ⟨⟨q.length, Nat.lt_succ_of_le (by simp)⟩, ?_⟩
    simpa [List.take_left, hq] using hproj he hx
  | infinite f =>
    have hcnt : (⋃ n : ℕ,
        match T (prefixList f n) with | some nd => proj nd.entries | none => ∅).Countable :=
      Set.countable_iUnion fun n ↦ by
        cases T (prefixList f n) with
        | none => exact Set.countable_empty
        | some nd => exact (hfin nd.entries).countable
    refine hcnt.mono ?_
    rintro x ⟨e, he, hx⟩
    rcases (mem_branchSet_infinite T f e).mp he with ⟨n, nd, hn, he⟩
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    rw [hn]; exact hproj he hx

/-- Every branch `BranchSet T b` contains only countably many first-dimension nominals, without
requiring `[Countable]` on `P`, `N₁`, or `N₂`. -/
theorem branchSetNoms1_branchSet_countable
    (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath) :
    (branchSetNoms1 (BranchSet T b)).Countable :=
  branchSet_node_noms_countable T b branchNoms1 branchNoms1_finite (fun e ↦ e.formula.noms1)
    (fun he hin ↦ mem_branchNoms1.mpr ⟨_, he, hin⟩)

/-- Every branch `BranchSet T b` contains only countably many second-dimension nominals, without
requiring `[Countable]` on `P`, `N₁`, or `N₂`. -/
theorem branchSetNoms2_branchSet_countable
    (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath) :
    (branchSetNoms2 (BranchSet T b)).Countable :=
  branchSet_node_noms_countable T b branchNoms2 branchNoms2_finite (fun e ↦ e.formula.noms2)
    (fun he han ↦ mem_branchNoms2.mpr ⟨_, he, han⟩)

end EntrySetsAndBranchNominals

section QuasiSubformulaAndInvariants

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Every single-step tableau transition preserves `entries` as a list prefix. -/
theorem step_entries_isPrefix {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    {children : List (TableauNode P N₁ N₂)} (hstep : Step c nd children)
    {nd' : TableauNode P N₁ N₂} (hmem : nd' ∈ children) : nd.entries <+: nd'.entries := by
  cases hstep <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> simp

/-- Along a derivation tableau, a child node at `p ++ [b]` arises from a `Step` on `T p`. -/
theorem derivation_step_of_succ {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {p : List Bool} {b : Bool} {nd nd' : TableauNode P N₁ N₂}
    (hp : T p = some nd) (hpb : T (p ++ [b]) = some nd') :
    ∃ children, Step c nd children ∧ nd' ∈ children := by
  rcases (isDerivationTableau_def c r T).mp hT with ⟨_, _, hstep⟩
  rcases hstep p nd hp with ⟨hF, hT'⟩ | ⟨_, hch⟩
  · cases b <;> [rw [hF] at hpb; rw [hT'] at hpb] <;> cases hpb
  · rcases hch with ⟨nd₁, hs, hF, hT'⟩ | ⟨ndL, ndR, hs, hF, hT'⟩
    · cases b
      · rw [hF] at hpb; cases hpb; exact ⟨[nd'], hs, List.mem_cons_self⟩
      · rw [hT'] at hpb; cases hpb
    · cases b
      · rw [hF] at hpb; cases hpb; exact ⟨[nd', ndR], hs, List.mem_cons_self⟩
      · rw [hT'] at hpb; cases hpb
        exact ⟨[ndL, nd'], hs, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- Induction principle for node invariants along any derivation tableau. -/
theorem node_inv_of_derivation {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    (Q : TableauNode P N₁ N₂ → Prop) (hroot : Q ⟨[⟨r, false⟩], [], []⟩)
    (hpres : ∀ {nd ch nd'}, Step c nd ch → nd' ∈ ch → Q nd → Q nd') :
    ∀ p nd, T p = some nd → Q nd := by
  intro p nd hp
  induction p using List.reverseRecOn generalizing nd with
  | nil => rw [((isDerivationTableau_def c r T).mp hT).1] at hp; cases hp; exact hroot
  | append_singleton q b ih =>
    obtain ⟨nd₀, hq⟩ := Option.isSome_iff_exists.mp
      (hT.isSome_of_prefix ⟨[b], rfl⟩ (by rw [hp]; rfl))
    obtain ⟨ch, hstep, hmem⟩ := derivation_step_of_succ hT hq hp
    exact hpres hstep hmem (ih nd₀ hq)

/-- Prefix order on branch paths lifts to list prefix order on node `entries`. -/
theorem entries_isPrefix_prefix {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {q p : List Bool} (hpre : q <+: p) {nd₀ nd : TableauNode P N₁ N₂}
    (hq : T q = some nd₀) (hp : T p = some nd) : nd₀.entries <+: nd.entries := by
  rcases hpre with ⟨suf, rfl⟩
  induction suf using List.reverseRecOn generalizing nd with
  | nil => rw [List.append_nil] at hp; rw [hq] at hp; cases hp; exact List.prefix_refl _
  | append_singleton suf' b ih =>
    rw [← List.append_assoc] at hp
    obtain ⟨nd', hq'⟩ := Option.isSome_iff_exists.mp
      (hT.isSome_of_prefix ⟨[b], rfl⟩ (by rw [hp]; rfl))
    obtain ⟨ch, hstep, hmem⟩ := derivation_step_of_succ hT hq' hp
    exact (ih hq').trans (step_entries_isPrefix hstep hmem)

private def EntryInv (c : HybridCalculus) (r : HplFormula P N₁ N₂)
    (e : TabEntry P N₁ N₂) : Prop :=
  (∀ i a φ, e.formula = .at1 i (.at2 a φ) → e.isAcc = false → IsQuasiSubformula φ r) ∧
  (e.isAcc = true →
    (∃ i k, e.formula = .at1 i (.dia1 (.nom1 k))) ∨
    (c ≠ .hpl ∧ ∃ i a b, e.formula = .at1 i (.at2 a (.dia2 (.nom2 b))))) ∧
  (∀ t s, e.formula = .at1 t (.nom1 s) ∨ e.formula = .at1 t (.neg (.nom1 s)) → s ∈ r.noms1) ∧
  (∀ t b, e.formula = .at2 t (.nom2 b) ∨ e.formula = .at2 t (.neg (.nom2 b)) → b ∈ r.noms2) ∧
  (∀ i k, e.formula = .at1 i (.dia1 (.nom1 k)) → e.isAcc = true)

private lemma entryInv_at1_at2_isAcc_false {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂} {acc : Bool}
    (hinv : EntryInv c r ⟨.at1 i (.at2 a φ), acc⟩)
    (hnot : ∀ b', φ ≠ .dia2 (.nom2 b')) : acc = false ∧ IsQuasiSubformula φ r := by
  cases acc with
  | false => exact ⟨rfl, hinv.1 i a φ rfl rfl⟩
  | true =>
    exfalso
    rcases hinv.2.1 rfl with ⟨_, _, h⟩ | ⟨_, _, _, b', h⟩
    · cases h
    · cases h; exact hnot b' rfl

private lemma entryInv_mkAt {c : HybridCalculus} {r φ : HplFormula P N₁ N₂} {i : N₁} {a : N₂}
    (hq : IsQuasiSubformula φ r) : EntryInv c r ⟨.at1 i (.at2 a φ), false⟩ :=
  ⟨fun _ _ _ h _ ↦ by cases h; exact hq, by simp,
    fun _ _ h ↦ h.elim (fun h ↦ by cases h) (fun h ↦ by cases h),
    fun _ _ h ↦ h.elim (fun h ↦ by cases h) (fun h ↦ by cases h),
    fun _ _ h ↦ by cases h⟩

private lemma entryInv_appendNew_one {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {nd nd' : TableauNode P N₁ N₂} {e₀ : TabEntry P N₁ N₂}
    (hnd : ∀ e ∈ nd.entries, EntryInv c r e) (hmem : nd' ∈ [appendNew nd [e₀]])
    (he₀ : EntryInv c r e₀) : ∀ e ∈ nd'.entries, EntryInv c r e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
  intro e he
  simp only [appendNew_entries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | rfl
  · exact hnd e h
  · exact he₀

private lemma entryInv_step {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {nd : TableauNode P N₁ N₂} {ch : List (TableauNode P N₁ N₂)}
    (hstep : Step c nd ch) (hnd : ∀ e ∈ nd.entries, EntryInv c r e) :
    ∀ nd' ∈ ch, ∀ e ∈ nd'.entries, EntryInv c r e := by
  intro nd' hmem
  cases hstep with
  | negNeg i a φ acc hm _ =>
    have ⟨_, hq⟩ := entryInv_at1_at2_isAcc_false (hnd _ hm) (fun _ h ↦ by cases h)
    exact entryInv_appendNew_one hnd hmem (entryInv_mkAt hq.neg_neg)
  | and i a φ ψ acc hm _ =>
    have ⟨_, hq⟩ := entryInv_at1_at2_isAcc_false (hnd _ hm) (fun _ h ↦ by cases h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    intro e he
    simp only [appendNew_entries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | rfl | rfl
    · exact hnd e h
    · exact entryInv_mkAt hq.and_left
    · exact entryInv_mkAt hq.and_right
  | negAnd i a φ ψ acc hm _ _ =>
    have ⟨_, hq⟩ := entryInv_at1_at2_isAcc_false (hnd _ hm) (fun _ h ↦ by cases h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact entryInv_appendNew_one hnd List.mem_cons_self (entryInv_mkAt hq.neg_and_left)
    · exact entryInv_appendNew_one hnd List.mem_cons_self (entryInv_mkAt hq.neg_and_right)
  | dia1 i j a φ hm _ _ =>
    have hq := (hnd _ hm).1 i a (.dia1 φ) rfl rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    intro e he; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | rfl | rfl
    · exact hnd e h
    · refine ⟨fun _ _ _ h _ ↦ (by cases h), fun _ ↦ Or.inl ⟨i, j, rfl⟩,
        fun _ _ h ↦ h.elim (fun h ↦ by cases h) (fun h ↦ by cases h),
        fun _ _ h ↦ h.elim (fun h ↦ by cases h) (fun h ↦ by cases h), fun _ _ _ ↦ rfl⟩
    · exact entryInv_mkAt hq.dia1
  | dia2 i a b φ _ hm _ _ =>
    have hq := (hnd _ hm).1 i a (.dia2 φ) rfl rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    intro e he; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | rfl | rfl
    · exact hnd e h
    · refine ⟨fun _ _ _ h _ ↦ (by cases h), by simp,
        fun _ _ h ↦ h.elim (fun h ↦ by cases h) (fun h ↦ by cases h),
        fun _ _ h ↦ h.elim (fun h ↦ by cases h) (fun h ↦ by cases h), fun _ _ h ↦ by cases h⟩
    · exact entryInv_mkAt hq.dia2
  | dia2d i a b φ hc hm _ _ =>
    have hq := (hnd _ hm).1 i a (.dia2 φ) rfl rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    intro e he; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | rfl | rfl
    · exact hnd e h
    · refine ⟨fun _ _ _ _ hf ↦ Bool.noConfusion hf, fun _ ↦ Or.inr ⟨hc, i, a, b, rfl⟩,
        fun _ _ h ↦ h.elim (fun h ↦ by cases h) (fun h ↦ by cases h),
        fun _ _ h ↦ h.elim (fun h ↦ by cases h) (fun h ↦ by cases h), fun _ _ h ↦ by cases h⟩
    · exact entryInv_mkAt hq.dia2
  | negDia1 i j a φ acc₁ acc₂ hm _ _ =>
    have ⟨_, hq⟩ := entryInv_at1_at2_isAcc_false (hnd _ hm) (fun _ h ↦ by cases h)
    exact entryInv_appendNew_one hnd hmem (entryInv_mkAt hq.neg_dia1)
  | negDia2 i a b φ acc₁ acc₂ _ hm _ _ =>
    have ⟨_, hq⟩ := entryInv_at1_at2_isAcc_false (hnd _ hm) (fun _ h ↦ by cases h)
    exact entryInv_appendNew_one hnd hmem (entryInv_mkAt hq.neg_dia2)
  | negDia2d i a b φ acc₁ acc₂ _ hm _ _ =>
    have ⟨_, hq⟩ := entryInv_at1_at2_isAcc_false (hnd _ hm) (fun _ h ↦ by cases h)
    exact entryInv_appendNew_one hnd hmem (entryInv_mkAt hq.neg_dia2)
  | at1 i j a φ acc hm _ =>
    have ⟨_, hq⟩ := entryInv_at1_at2_isAcc_false (hnd _ hm) (fun _ h ↦ by cases h)
    exact entryInv_appendNew_one hnd hmem (entryInv_mkAt hq.at1)
  | at2 i a b φ acc hm _ =>
    have ⟨_, hq⟩ := entryInv_at1_at2_isAcc_false (hnd _ hm) (fun _ h ↦ by cases h)
    exact entryInv_appendNew_one hnd hmem (entryInv_mkAt hq.at2)
  | negAt1 i j a φ acc hm _ =>
    have ⟨_, hq⟩ := entryInv_at1_at2_isAcc_false (hnd _ hm) (fun _ h ↦ by cases h)
    exact entryInv_appendNew_one hnd hmem (entryInv_mkAt hq.neg_at1)
  | negAt2 i a b φ acc hm _ =>
    have ⟨_, hq⟩ := entryInv_at1_at2_isAcc_false (hnd _ hm) (fun _ h ↦ by cases h)
    exact entryInv_appendNew_one hnd hmem (entryInv_mkAt hq.neg_at2)
  | red1 i a s acc hs hm _ =>
    have hnot : ∀ b', s ≠ .dia2 (.nom2 b') := fun b' h ↦ by
      subst h; rcases isNom1Lit_iff.mp hs with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
    have ⟨_, hq⟩ := entryInv_at1_at2_isAcc_false (hnd _ hm) hnot
    refine entryInv_appendNew_one hnd hmem ⟨?_, by simp, ?_, ?_, ?_⟩
    · intro _ _ _ h _; cases h; rcases isNom1Lit_iff.mp hs with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
    · rintro _ _ (h | h) <;> cases h <;> exact hq.noms1_subset (by simp)
    · rintro _ _ (h | h) <;> cases h
    · intro _ _ h; cases h; rcases isNom1Lit_iff.mp hs with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
  | red2 i a t acc ht hm _ =>
    have hnot : ∀ b', t ≠ .dia2 (.nom2 b') := fun b' h ↦ by
      subst h; rcases isNom2Lit_iff.mp ht with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
    have ⟨_, hq⟩ := entryInv_at1_at2_isAcc_false (hnd _ hm) hnot
    refine entryInv_appendNew_one hnd hmem ⟨fun _ _ _ h _ ↦ (by cases h), by simp, ?_, ?_, ?_⟩
    · rintro _ _ (h | h) <;> cases h
    · rintro _ _ (h | h) <;> cases h <;> exact hq.noms2_subset (by simp)
    · intro _ _ h; cases h
  | neg1 i j acc hm _ =>
    have hj := (hnd _ hm).2.2.1 i j (Or.inr rfl)
    refine entryInv_appendNew_one hnd hmem
      ⟨fun _ _ _ h _ ↦ (by cases h), by simp, ?_, ?_, ?_⟩
    · rintro _ _ (h | h) <;> cases h; exact hj
    · rintro _ _ (h | h) <;> cases h
    · intro _ _ h; cases h
  | neg2 a b acc hm _ =>
    have hb := (hnd _ hm).2.2.2.1 a b (Or.inr rfl)
    refine entryInv_appendNew_one hnd hmem
      ⟨fun _ _ _ h _ ↦ (by cases h), by simp, ?_, ?_, ?_⟩
    · rintro _ _ (h | h) <;> cases h
    · rintro _ _ (h | h) <;> cases h; exact hb
    · intro _ _ h; cases h
  | id1 i j a φ acc₁ acc₂ hm₁ _ hacc _ =>
    have hq : IsQuasiSubformula φ r := by
      rcases hacc with rfl | ⟨rfl, _⟩
      · cases acc₁ with
        | false => exact (hnd _ hm₁).1 i a φ rfl rfl
        | true =>
          rcases (hnd _ hm₁).2.1 rfl with ⟨_, _, h⟩ | ⟨hne, _⟩
          · cases h
          · exact False.elim (hne rfl)
      · exact (hnd _ hm₁).1 i a φ rfl rfl
    exact entryInv_appendNew_one hnd hmem (entryInv_mkAt hq)
  | id2 i a b φ acc₁ acc₂ hm₁ _ hacc _ =>
    have hq : IsQuasiSubformula φ r := by
      rcases hacc with rfl | ⟨rfl, _⟩
      · cases acc₁ with
        | false => exact (hnd _ hm₁).1 i a φ rfl rfl
        | true =>
          rcases (hnd _ hm₁).2.1 rfl with ⟨_, _, h⟩ | ⟨hne, _⟩
          · cases h
          · exact False.elim (hne rfl)
      · exact (hnd _ hm₁).1 i a φ rfl rfl
    exact entryInv_appendNew_one hnd hmem (entryInv_mkAt hq)
  | id1' i j s acc₁ acc₂ hs hm₁ _ _ =>
    have hinv₁ := hnd _ hm₁
    refine entryInv_appendNew_one hnd hmem ⟨?_, by simp, ?_, ?_, ?_⟩
    · intro _ _ _ h _; cases h; rcases isNom1Lit_iff.mp hs with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
    · rintro _ _ (h | h) <;> cases h
      · exact hinv₁.2.2.1 i _ (Or.inl rfl)
      · exact hinv₁.2.2.1 i _ (Or.inr rfl)
    · rintro _ _ (h | h) <;> cases h
    · intro _ _ h; cases h; rcases isNom1Lit_iff.mp hs with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
  | id2' a b t acc₁ acc₂ ht hm₁ _ _ =>
    have hinv₁ := hnd _ hm₁
    refine entryInv_appendNew_one hnd hmem ⟨fun _ _ _ h _ ↦ (by cases h), by simp, ?_, ?_, ?_⟩
    · rintro _ _ (h | h) <;> cases h
    · rintro _ _ (h | h) <;> cases h
      · exact hinv₁.2.2.2.1 a _ (Or.inl rfl)
      · exact hinv₁.2.2.2.1 a _ (Or.inr rfl)
    · intro _ _ h; cases h
  | dec i j a b hc _ _ _ =>
    have hne : c ≠ .hpl := by rcases hc with rfl | rfl <;> decide
    exact entryInv_appendNew_one hnd hmem
      ⟨fun _ _ _ _ hf ↦ Bool.noConfusion hf, fun _ ↦ Or.inr ⟨hne, i, a, b, rfl⟩,
        fun _ _ h ↦ h.elim (fun h ↦ by cases h) (fun h ↦ by cases h),
        fun _ _ h ↦ h.elim (fun h ↦ by cases h) (fun h ↦ by cases h),
        fun _ _ h ↦ by cases h⟩
  | bridge1 i j k acc _ _ _ _ =>
    exact entryInv_appendNew_one hnd hmem
      ⟨fun _ _ _ _ hf ↦ Bool.noConfusion hf, fun _ ↦ Or.inl ⟨i, k, rfl⟩,
        fun _ _ h ↦ h.elim (fun h ↦ by cases h) (fun h ↦ by cases h),
        fun _ _ h ↦ h.elim (fun h ↦ by cases h) (fun h ↦ by cases h),
        fun _ _ _ ↦ rfl⟩

private lemma entryInv_of_mem_branchSet {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂}
    {r : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T)
    {b : BranchPath} {e : TabEntry P N₁ N₂} (he : e ∈ BranchSet T b) : EntryInv c r e := by
  have hnode : ∀ p nd, T p = some nd → ∀ e' ∈ nd.entries, EntryInv c r e' := by
    refine node_inv_of_derivation hT (fun nd ↦ ∀ e' ∈ nd.entries, EntryInv c r e') ?_ ?_
    · intro e' he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'; subst he'
      exact entryInv_mkAt (isQuasiSubformula_refl r)
    · exact fun hs hm hnd ↦ entryInv_step hs hnd _ hm
  cases b with
  | finite p =>
    rcases (mem_branchSet_finite T p e).mp he with ⟨_, _, nd, hq, he⟩
    exact hnode _ nd hq e he
  | infinite f =>
    rcases (mem_branchSet_infinite T f e).mp he with ⟨_, nd, hn, he⟩
    exact hnode _ nd hn e he

/-- Structural accessibility classification on any branch of a derivation tableau rooted at
`@_i₀ @_a₀ r`: every entry with `isAcc = true` has formula `@_i ◇₁k` or (when `c ≠ .hpl`)
`@_i @_a ◇₂b'`. -/
theorem isAcc_false_or_dia_of_mem_branchSet {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂}
    {r : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T)
    {b : BranchPath} {e : TabEntry P N₁ N₂} (he : e ∈ BranchSet T b)
    (hacc : e.isAcc = true) :
    (∃ i k, e.formula = .at1 i (.dia1 (.nom1 k))) ∨
      (c ≠ .hpl ∧ ∃ i a b', e.formula = .at1 i (.at2 a (.dia2 (.nom2 b')))) :=
  (entryInv_of_mem_branchSet hT he).2.1 hacc

/-- Forced accessibility flag on first-dimension accessibility entries: in any derivation tableau
rooted at `@_i₀ @_a₀ r`, every `@_i ◇₁k` entry in `BranchSet T b` carries `isAcc = true`. -/
theorem isAcc_true_of_mem_branchSet_at1_dia1 {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂}
    {r : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T)
    {b : BranchPath} {i k : N₁}
    (h : EntrySetHasFormula (BranchSet T b) (.at1 i (.dia1 (.nom1 k)))) :
    ⟨.at1 i (.dia1 (.nom1 k)), true⟩ ∈ BranchSet T b := by
  obtain ⟨acc, hmem⟩ := h
  have htrue := (entryInv_of_mem_branchSet hT hmem).2.2.2.2 i k rfl
  dsimp only at htrue
  rwa [htrue] at hmem

/-- Quasi-subformula property for HPL: every doubly prefixed entry `⟨@_i @_a φ, acc⟩` on a branch
of an HPL derivation tableau rooted at `@_i₀ @_a₀ r` has `acc = false` and
`IsQuasiSubformula φ r`. -/
theorem isQuasiSubformula_and_isAcc_false_of_mem_branchSet_hpl {i₀ : N₁} {a₀ : N₂}
    {r : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau .hpl (.at1 i₀ (.at2 a₀ r)) T)
    {b : BranchPath} {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂} {acc : Bool}
    (he : ⟨.at1 i (.at2 a φ), acc⟩ ∈ BranchSet T b) :
    acc = false ∧ IsQuasiSubformula φ r := by
  have hinv := entryInv_of_mem_branchSet hT he
  cases acc with
  | false => exact ⟨rfl, hinv.1 i a φ rfl rfl⟩
  | true =>
    rcases hinv.2.1 rfl with ⟨_, _, h⟩ | ⟨hne, _⟩
    · cases h
    · exact False.elim (hne rfl)

/-- Quasi-subformula property for HPL in branch-formula form: every `@_i @_a φ` in
`BranchFormulas T b` for an HPL derivation tableau rooted at `@_i₀ @_a₀ r` satisfies
`IsQuasiSubformula φ r`. -/
theorem isQuasiSubformula_of_mem_branchFormulas_hpl {i₀ : N₁} {a₀ : N₂}
    {r : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau .hpl (.at1 i₀ (.at2 a₀ r)) T)
    {b : BranchPath} {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    (hmem : .at1 i (.at2 a φ) ∈ BranchFormulas T b) : IsQuasiSubformula φ r := by
  obtain ⟨_, he⟩ := (mem_branchFormulas_iff T b _).mp hmem
  exact (isQuasiSubformula_and_isAcc_false_of_mem_branchSet_hpl hT he).2

/-- Quasi-subformula property across all calculi: every doubly prefixed entry `⟨@_i @_a φ, acc⟩`
on a branch of a derivation tableau rooted at `@_i₀ @_a₀ r` satisfies `IsQuasiSubformula φ r` or
is a non-HPL accessibility entry `@_i @_a ◇₂b'`. -/
theorem isQuasiSubformula_or_acc_dia2_of_mem_branchSet {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂}
    {r : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T)
    {b : BranchPath} {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂} {acc : Bool}
    (he : ⟨.at1 i (.at2 a φ), acc⟩ ∈ BranchSet T b) :
    IsQuasiSubformula φ r ∨ (acc = true ∧ c ≠ .hpl ∧ ∃ b', φ = .dia2 (.nom2 b')) := by
  have hinv := entryInv_of_mem_branchSet hT he
  cases acc with
  | false => exact Or.inl (hinv.1 i a φ rfl rfl)
  | true =>
    rcases hinv.2.1 rfl with ⟨_, _, h⟩ | ⟨hc, _, _, b', h⟩
    · cases h
    · cases h; exact Or.inr ⟨rfl, hc, b', rfl⟩

/-- Every non-accessibility doubly prefixed entry `⟨@_i @_a φ, false⟩` on a branch of any
derivation tableau rooted at `@_i₀ @_a₀ r` satisfies `IsQuasiSubformula φ r`. -/
theorem isQuasiSubformula_of_mem_branchSet_isAcc_false {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂}
    {r : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T)
    {b : BranchPath} {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    (he : ⟨.at1 i (.at2 a φ), false⟩ ∈ BranchSet T b) : IsQuasiSubformula φ r :=
  (entryInv_of_mem_branchSet hT he).1 i a φ rfl rfl

/-- Right-nominal containment (positive `N₁` case): `@_t s` occurring on a branch of a tableau
rooted at `@_i₀ @_a₀ r` implies `s ∈ r.noms1`. -/
theorem mem_noms1_of_entrySetHasFormula_at1_nom1 {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂}
    {r : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) {b : BranchPath} {t s : N₁}
    (hmem : EntrySetHasFormula (BranchSet T b) (.at1 t (.nom1 s))) : s ∈ r.noms1 :=
  let ⟨_, he⟩ := hmem; (entryInv_of_mem_branchSet hT he).2.2.1 t s (Or.inl rfl)

/-- Right-nominal containment (negative `N₁` case): `@_t ¬s` occurring on a branch of a tableau
rooted at `@_i₀ @_a₀ r` implies `s ∈ r.noms1`. -/
theorem mem_noms1_of_entrySetHasFormula_at1_neg_nom1 {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂}
    {r : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) {b : BranchPath} {t s : N₁}
    (hmem : EntrySetHasFormula (BranchSet T b) (.at1 t (.neg (.nom1 s)))) : s ∈ r.noms1 :=
  let ⟨_, he⟩ := hmem; (entryInv_of_mem_branchSet hT he).2.2.1 t s (Or.inr rfl)

/-- Right-nominal containment (positive `N₂` case): `@_t c'` occurring on a branch of a tableau
rooted at `@_i₀ @_a₀ r` implies `c' ∈ r.noms2`. -/
theorem mem_noms2_of_entrySetHasFormula_at2_nom2 {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂}
    {r : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) {b : BranchPath} {t c' : N₂}
    (hmem : EntrySetHasFormula (BranchSet T b) (.at2 t (.nom2 c'))) : c' ∈ r.noms2 :=
  let ⟨_, he⟩ := hmem; (entryInv_of_mem_branchSet hT he).2.2.2.1 t c' (Or.inl rfl)

/-- Right-nominal containment (negative `N₂` case): `@_t ¬c'` occurring on a branch of a tableau
rooted at `@_i₀ @_a₀ r` implies `c' ∈ r.noms2`. -/
theorem mem_noms2_of_entrySetHasFormula_at2_neg_nom2 {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂}
    {r : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) {b : BranchPath} {t c' : N₂}
    (hmem : EntrySetHasFormula (BranchSet T b) (.at2 t (.neg (.nom2 c')))) : c' ∈ r.noms2 :=
  let ⟨_, he⟩ := hmem; (entryInv_of_mem_branchSet hT he).2.2.2.1 t c' (Or.inr rfl)

/-- Predicate asserting that no nominal equality `@_i j` or `@_a b` in `S` carries an
accessibility flag `true`. -/
def NoAccNom (S : Set (TabEntry P N₁ N₂)) : Prop :=
  (∀ i j, ⟨.at1 i (.nom1 j), true⟩ ∉ S) ∧ (∀ a b, ⟨.at2 a (.nom2 b), true⟩ ∉ S)

/-- Definitional expansion of `NoAccNom`. -/
lemma noAccNom_def (S : Set (TabEntry P N₁ N₂)) :
    NoAccNom S =
      ((∀ i j, ⟨.at1 i (.nom1 j), true⟩ ∉ S) ∧ (∀ a b, ⟨.at2 a (.nom2 b), true⟩ ∉ S)) := rfl

/-- Characterization of `NoAccNom`. -/
lemma noAccNom_iff {S : Set (TabEntry P N₁ N₂)} :
    NoAccNom S ↔
      (∀ i j, ⟨.at1 i (.nom1 j), true⟩ ∉ S) ∧ (∀ a b, ⟨.at2 a (.nom2 b), true⟩ ∉ S) := Iff.rfl

/-- Every branch of any derivation tableau rooted at `@_i₀ @_a₀ r` satisfies `NoAccNom`. -/
theorem noAccNom_branchSet {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) (b : BranchPath) :
    NoAccNom (BranchSet T b) := by
  refine ⟨fun i j he ↦ ?_, fun a b' he ↦ ?_⟩
  · rcases isAcc_false_or_dia_of_mem_branchSet hT he rfl with
      ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  · rcases isAcc_false_or_dia_of_mem_branchSet hT he rfl with
      ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h

/-- Under `NoAccNom S`, any `@_i j` in `S` has `isAcc = false`. -/
theorem mem_at1_nom1_isAcc_false {S : Set (TabEntry P N₁ N₂)} (hno : NoAccNom S) {i j : N₁}
    (h : EntrySetHasFormula S (.at1 i (.nom1 j))) : ⟨.at1 i (.nom1 j), false⟩ ∈ S := by
  obtain ⟨acc, hacc⟩ := h
  cases acc with
  | false => exact hacc
  | true => exact False.elim ((noAccNom_iff.mp hno).1 i j hacc)

/-- Under `NoAccNom S`, any `@_a b` in `S` has `isAcc = false`. -/
theorem mem_at2_nom2_isAcc_false {S : Set (TabEntry P N₁ N₂)} (hno : NoAccNom S) {a b : N₂}
    (h : EntrySetHasFormula S (.at2 a (.nom2 b))) : ⟨.at2 a (.nom2 b), false⟩ ∈ S := by
  obtain ⟨acc, hacc⟩ := h
  cases acc with
  | false => exact hacc
  | true => exact False.elim ((noAccNom_iff.mp hno).2 a b hacc)

/-- Root entry persistence: `⟨r, false⟩ ∈ BranchSet T b` for every branch path `b` of any
derivation tableau rooted at `r`. -/
theorem root_mem_branchSet {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    (b : BranchPath) : ⟨r, false⟩ ∈ BranchSet T b := by
  have hroot := ((isDerivationTableau_def c r T).mp hT).1
  cases b with
  | finite p =>
    exact (mem_branchSet_finite T p _).mpr
      ⟨[], List.nil_prefix, ⟨[⟨r, false⟩], [], []⟩, hroot, List.mem_cons_self⟩
  | infinite f =>
    exact (mem_branchSet_infinite T f _).mpr
      ⟨0, ⟨[⟨r, false⟩], [], []⟩, by simpa [prefixList_zero] using hroot, List.mem_cons_self⟩

/-- Root formula persistence on every branch of any derivation tableau. -/
theorem entrySetHasFormula_root {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    (b : BranchPath) : EntrySetHasFormula (BranchSet T b) r :=
  ⟨false, root_mem_branchSet hT b⟩

end QuasiSubformulaAndInvariants

section SaturationPredicate

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Saturation predicate `IsSaturated c S` encoding all rule closure conditions of calculus `c`
in 1-to-1 correspondence with `Step c`. -/
def IsSaturated (c : HybridCalculus) (S : Set (TabEntry P N₁ N₂)) : Prop :=
  (∀ i a φ, EntrySetHasFormula S (.at1 i (.at2 a (.neg (.neg φ)))) →
    ⟨.at1 i (.at2 a φ), false⟩ ∈ S) ∧
  (∀ i a φ ψ, EntrySetHasFormula S (.at1 i (.at2 a (.and φ ψ))) →
    ⟨.at1 i (.at2 a φ), false⟩ ∈ S ∧ ⟨.at1 i (.at2 a ψ), false⟩ ∈ S) ∧
  (∀ i a φ ψ, EntrySetHasFormula S (.at1 i (.at2 a (.neg (.and φ ψ)))) →
    ⟨.at1 i (.at2 a (.neg φ)), false⟩ ∈ S ∨ ⟨.at1 i (.at2 a (.neg ψ)), false⟩ ∈ S) ∧
  (∀ i a φ, ⟨.at1 i (.at2 a (.dia1 φ)), false⟩ ∈ S →
    ∃ j, ⟨.at1 i (.dia1 (.nom1 j)), true⟩ ∈ S ∧ ⟨.at1 j (.at2 a φ), false⟩ ∈ S) ∧
  (c = .hpl → ∀ i a φ, ⟨.at1 i (.at2 a (.dia2 φ)), false⟩ ∈ S →
    ∃ b, ⟨.at2 a (.dia2 (.nom2 b)), false⟩ ∈ S ∧ ⟨.at1 i (.at2 b φ), false⟩ ∈ S) ∧
  (c ≠ .hpl → ∀ i a φ, ⟨.at1 i (.at2 a (.dia2 φ)), false⟩ ∈ S →
    ∃ b, ⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩ ∈ S ∧ ⟨.at1 i (.at2 b φ), false⟩ ∈ S) ∧
  (∀ i j a φ, EntrySetHasFormula S (.at1 i (.at2 a (.neg (.dia1 φ)))) →
    EntrySetHasFormula S (.at1 i (.dia1 (.nom1 j))) → ⟨.at1 j (.at2 a (.neg φ)), false⟩ ∈ S) ∧
  (c = .hpl → ∀ i a b φ, EntrySetHasFormula S (.at1 i (.at2 a (.neg (.dia2 φ)))) →
    EntrySetHasFormula S (.at2 a (.dia2 (.nom2 b))) → ⟨.at1 i (.at2 b (.neg φ)), false⟩ ∈ S) ∧
  (c ≠ .hpl → ∀ i a b φ, EntrySetHasFormula S (.at1 i (.at2 a (.neg (.dia2 φ)))) →
    EntrySetHasFormula S (.at1 i (.at2 a (.dia2 (.nom2 b)))) →
    ⟨.at1 i (.at2 b (.neg φ)), false⟩ ∈ S) ∧
  (∀ i j a φ, EntrySetHasFormula S (.at1 i (.at2 a (.at1 j φ))) →
    ⟨.at1 j (.at2 a φ), false⟩ ∈ S) ∧
  (∀ i a b φ, EntrySetHasFormula S (.at1 i (.at2 a (.at2 b φ))) →
    ⟨.at1 i (.at2 b φ), false⟩ ∈ S) ∧
  (∀ i j a φ, EntrySetHasFormula S (.at1 i (.at2 a (.neg (.at1 j φ)))) →
    ⟨.at1 j (.at2 a (.neg φ)), false⟩ ∈ S) ∧
  (∀ i a b φ, EntrySetHasFormula S (.at1 i (.at2 a (.neg (.at2 b φ)))) →
    ⟨.at1 i (.at2 b (.neg φ)), false⟩ ∈ S) ∧
  (∀ i a s, IsNom1Lit s → EntrySetHasFormula S (.at1 i (.at2 a s)) → ⟨.at1 i s, false⟩ ∈ S) ∧
  (∀ i a t, IsNom2Lit t → EntrySetHasFormula S (.at1 i (.at2 a t)) → ⟨.at2 a t, false⟩ ∈ S) ∧
  (∀ i j, EntrySetHasFormula S (.at1 i (.neg (.nom1 j))) → ⟨.at1 j (.nom1 j), false⟩ ∈ S) ∧
  (∀ a b, EntrySetHasFormula S (.at2 a (.neg (.nom2 b))) → ⟨.at2 b (.nom2 b), false⟩ ∈ S) ∧
  (∀ i j a φ acc₁ acc₂, ⟨.at1 i (.at2 a φ), acc₁⟩ ∈ S → ⟨.at1 i (.nom1 j), acc₂⟩ ∈ S →
    (c = .hpl ∨ (acc₁ = false ∧ acc₂ = false)) → ⟨.at1 j (.at2 a φ), false⟩ ∈ S) ∧
  (∀ i a b φ acc₁ acc₂, ⟨.at1 i (.at2 a φ), acc₁⟩ ∈ S → ⟨.at2 a (.nom2 b), acc₂⟩ ∈ S →
    (c = .hpl ∨ (acc₁ = false ∧ acc₂ = false)) → ⟨.at1 i (.at2 b φ), false⟩ ∈ S) ∧
  (∀ i j s, IsNom1Lit s → EntrySetHasFormula S (.at1 i s) →
    EntrySetHasFormula S (.at1 i (.nom1 j)) → ⟨.at1 j s, false⟩ ∈ S) ∧
  (∀ a b t, IsNom2Lit t → EntrySetHasFormula S (.at2 a t) →
    EntrySetHasFormula S (.at2 a (.nom2 b)) → ⟨.at2 b t, false⟩ ∈ S) ∧
  ((c = .tabDec ∨ c = .tabDecBridge) → ∀ i j a b,
    ⟨.at1 i (.dia1 (.nom1 j)), true⟩ ∈ S → ⟨.at1 j (.at2 a (.dia2 (.nom2 b))), true⟩ ∈ S →
    ⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩ ∈ S) ∧
  (c = .tabDecBridge → ∀ i j k, ⟨.at1 i (.dia1 (.nom1 j)), true⟩ ∈ S →
    EntrySetHasFormula S (.at1 j (.nom1 k)) → ⟨.at1 i (.dia1 (.nom1 k)), true⟩ ∈ S)

/-- Definitional expansion of `IsSaturated`. -/
lemma isSaturated_def (c : HybridCalculus) (S : Set (TabEntry P N₁ N₂)) :
    IsSaturated c S =
      ((∀ i a φ, EntrySetHasFormula S (.at1 i (.at2 a (.neg (.neg φ)))) →
          ⟨.at1 i (.at2 a φ), false⟩ ∈ S) ∧
        (∀ i a φ ψ, EntrySetHasFormula S (.at1 i (.at2 a (.and φ ψ))) →
          ⟨.at1 i (.at2 a φ), false⟩ ∈ S ∧ ⟨.at1 i (.at2 a ψ), false⟩ ∈ S) ∧
        (∀ i a φ ψ, EntrySetHasFormula S (.at1 i (.at2 a (.neg (.and φ ψ)))) →
          ⟨.at1 i (.at2 a (.neg φ)), false⟩ ∈ S ∨ ⟨.at1 i (.at2 a (.neg ψ)), false⟩ ∈ S) ∧
        (∀ i a φ, ⟨.at1 i (.at2 a (.dia1 φ)), false⟩ ∈ S →
          ∃ j, ⟨.at1 i (.dia1 (.nom1 j)), true⟩ ∈ S ∧ ⟨.at1 j (.at2 a φ), false⟩ ∈ S) ∧
        (c = .hpl → ∀ i a φ, ⟨.at1 i (.at2 a (.dia2 φ)), false⟩ ∈ S →
          ∃ b, ⟨.at2 a (.dia2 (.nom2 b)), false⟩ ∈ S ∧ ⟨.at1 i (.at2 b φ), false⟩ ∈ S) ∧
        (c ≠ .hpl → ∀ i a φ, ⟨.at1 i (.at2 a (.dia2 φ)), false⟩ ∈ S →
          ∃ b, ⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩ ∈ S ∧ ⟨.at1 i (.at2 b φ), false⟩ ∈ S) ∧
        (∀ i j a φ, EntrySetHasFormula S (.at1 i (.at2 a (.neg (.dia1 φ)))) →
          EntrySetHasFormula S (.at1 i (.dia1 (.nom1 j))) →
          ⟨.at1 j (.at2 a (.neg φ)), false⟩ ∈ S) ∧
        (c = .hpl → ∀ i a b φ, EntrySetHasFormula S (.at1 i (.at2 a (.neg (.dia2 φ)))) →
          EntrySetHasFormula S (.at2 a (.dia2 (.nom2 b))) →
          ⟨.at1 i (.at2 b (.neg φ)), false⟩ ∈ S) ∧
        (c ≠ .hpl → ∀ i a b φ, EntrySetHasFormula S (.at1 i (.at2 a (.neg (.dia2 φ)))) →
          EntrySetHasFormula S (.at1 i (.at2 a (.dia2 (.nom2 b)))) →
          ⟨.at1 i (.at2 b (.neg φ)), false⟩ ∈ S) ∧
        (∀ i j a φ, EntrySetHasFormula S (.at1 i (.at2 a (.at1 j φ))) →
          ⟨.at1 j (.at2 a φ), false⟩ ∈ S) ∧
        (∀ i a b φ, EntrySetHasFormula S (.at1 i (.at2 a (.at2 b φ))) →
          ⟨.at1 i (.at2 b φ), false⟩ ∈ S) ∧
        (∀ i j a φ, EntrySetHasFormula S (.at1 i (.at2 a (.neg (.at1 j φ)))) →
          ⟨.at1 j (.at2 a (.neg φ)), false⟩ ∈ S) ∧
        (∀ i a b φ, EntrySetHasFormula S (.at1 i (.at2 a (.neg (.at2 b φ)))) →
          ⟨.at1 i (.at2 b (.neg φ)), false⟩ ∈ S) ∧
        (∀ i a s, IsNom1Lit s → EntrySetHasFormula S (.at1 i (.at2 a s)) →
          ⟨.at1 i s, false⟩ ∈ S) ∧
        (∀ i a t, IsNom2Lit t → EntrySetHasFormula S (.at1 i (.at2 a t)) →
          ⟨.at2 a t, false⟩ ∈ S) ∧
        (∀ i j, EntrySetHasFormula S (.at1 i (.neg (.nom1 j))) →
          ⟨.at1 j (.nom1 j), false⟩ ∈ S) ∧
        (∀ a b, EntrySetHasFormula S (.at2 a (.neg (.nom2 b))) →
          ⟨.at2 b (.nom2 b), false⟩ ∈ S) ∧
        (∀ i j a φ acc₁ acc₂, ⟨.at1 i (.at2 a φ), acc₁⟩ ∈ S → ⟨.at1 i (.nom1 j), acc₂⟩ ∈ S →
          (c = .hpl ∨ (acc₁ = false ∧ acc₂ = false)) → ⟨.at1 j (.at2 a φ), false⟩ ∈ S) ∧
        (∀ i a b φ acc₁ acc₂, ⟨.at1 i (.at2 a φ), acc₁⟩ ∈ S → ⟨.at2 a (.nom2 b), acc₂⟩ ∈ S →
          (c = .hpl ∨ (acc₁ = false ∧ acc₂ = false)) → ⟨.at1 i (.at2 b φ), false⟩ ∈ S) ∧
        (∀ i j s, IsNom1Lit s → EntrySetHasFormula S (.at1 i s) →
          EntrySetHasFormula S (.at1 i (.nom1 j)) → ⟨.at1 j s, false⟩ ∈ S) ∧
        (∀ a b t, IsNom2Lit t → EntrySetHasFormula S (.at2 a t) →
          EntrySetHasFormula S (.at2 a (.nom2 b)) → ⟨.at2 b t, false⟩ ∈ S) ∧
        ((c = .tabDec ∨ c = .tabDecBridge) → ∀ i j a b,
          ⟨.at1 i (.dia1 (.nom1 j)), true⟩ ∈ S →
          ⟨.at1 j (.at2 a (.dia2 (.nom2 b))), true⟩ ∈ S →
          ⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩ ∈ S) ∧
        (c = .tabDecBridge → ∀ i j k, ⟨.at1 i (.dia1 (.nom1 j)), true⟩ ∈ S →
          EntrySetHasFormula S (.at1 j (.nom1 k)) → ⟨.at1 i (.dia1 (.nom1 k)), true⟩ ∈ S)) := rfl

section SaturationProjections

variable {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}

/-- Projection of `IsSaturated` for $[\neg\neg]$. -/
theorem IsSaturated.negNeg (hsat : IsSaturated c S) {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    (h : EntrySetHasFormula S (.at1 i (.at2 a (.neg (.neg φ))))) :
    ⟨.at1 i (.at2 a φ), false⟩ ∈ S := hsat.1 i a φ h

/-- Projection of `IsSaturated` for $[\land]$. -/
theorem IsSaturated.and (hsat : IsSaturated c S) {i : N₁} {a : N₂} {φ ψ : HplFormula P N₁ N₂}
    (h : EntrySetHasFormula S (.at1 i (.at2 a (.and φ ψ)))) :
    ⟨.at1 i (.at2 a φ), false⟩ ∈ S ∧ ⟨.at1 i (.at2 a ψ), false⟩ ∈ S := hsat.2.1 i a φ ψ h

/-- Projection of `IsSaturated` for $[\neg\land]$. -/
theorem IsSaturated.negAnd (hsat : IsSaturated c S) {i : N₁} {a : N₂} {φ ψ : HplFormula P N₁ N₂}
    (h : EntrySetHasFormula S (.at1 i (.at2 a (.neg (.and φ ψ))))) :
    ⟨.at1 i (.at2 a (.neg φ)), false⟩ ∈ S ∨ ⟨.at1 i (.at2 a (.neg ψ)), false⟩ ∈ S :=
  hsat.2.2.1 i a φ ψ h

/-- Projection of `IsSaturated` for $[\diamondsuit_1]$. -/
theorem IsSaturated.dia1 (hsat : IsSaturated c S) {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    (h : ⟨.at1 i (.at2 a (.dia1 φ)), false⟩ ∈ S) :
    ∃ j, ⟨.at1 i (.dia1 (.nom1 j)), true⟩ ∈ S ∧ ⟨.at1 j (.at2 a φ), false⟩ ∈ S :=
  hsat.2.2.2.1 i a φ h

/-- Projection of `IsSaturated` for $[\diamondsuit_2]$ (HPL). -/
theorem IsSaturated.dia2 (hsat : IsSaturated .hpl S) {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    (h : ⟨.at1 i (.at2 a (.dia2 φ)), false⟩ ∈ S) :
    ∃ b, ⟨.at2 a (.dia2 (.nom2 b)), false⟩ ∈ S ∧ ⟨.at1 i (.at2 b φ), false⟩ ∈ S :=
  hsat.2.2.2.2.1 rfl i a φ h

/-- Projection of `IsSaturated` for $[\diamondsuit_2^d]$ (non-HPL calculi). -/
theorem IsSaturated.dia2d (hsat : IsSaturated c S) (hc : c ≠ .hpl) {i : N₁} {a : N₂}
    {φ : HplFormula P N₁ N₂} (h : ⟨.at1 i (.at2 a (.dia2 φ)), false⟩ ∈ S) :
    ∃ b, ⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩ ∈ S ∧ ⟨.at1 i (.at2 b φ), false⟩ ∈ S :=
  hsat.2.2.2.2.2.1 hc i a φ h

/-- Projection of `IsSaturated` for $[\neg\diamondsuit_1]$. -/
theorem IsSaturated.negDia1 (hsat : IsSaturated c S) {i j : N₁} {a : N₂}
    {φ : HplFormula P N₁ N₂} (h₁ : EntrySetHasFormula S (.at1 i (.at2 a (.neg (.dia1 φ)))))
    (h₂ : EntrySetHasFormula S (.at1 i (.dia1 (.nom1 j)))) :
    ⟨.at1 j (.at2 a (.neg φ)), false⟩ ∈ S := hsat.2.2.2.2.2.2.1 i j a φ h₁ h₂

/-- Projection of `IsSaturated` for $[\neg\diamondsuit_2]$ (HPL). -/
theorem IsSaturated.negDia2 (hsat : IsSaturated .hpl S) {i : N₁} {a b : N₂}
    {φ : HplFormula P N₁ N₂} (h₁ : EntrySetHasFormula S (.at1 i (.at2 a (.neg (.dia2 φ)))))
    (h₂ : EntrySetHasFormula S (.at2 a (.dia2 (.nom2 b)))) :
    ⟨.at1 i (.at2 b (.neg φ)), false⟩ ∈ S := hsat.2.2.2.2.2.2.2.1 rfl i a b φ h₁ h₂

/-- Projection of `IsSaturated` for $[\neg\diamondsuit_2^d]$ (non-HPL calculi). -/
theorem IsSaturated.negDia2d (hsat : IsSaturated c S) (hc : c ≠ .hpl) {i : N₁} {a b : N₂}
    {φ : HplFormula P N₁ N₂} (h₁ : EntrySetHasFormula S (.at1 i (.at2 a (.neg (.dia2 φ)))))
    (h₂ : EntrySetHasFormula S (.at1 i (.at2 a (.dia2 (.nom2 b))))) :
    ⟨.at1 i (.at2 b (.neg φ)), false⟩ ∈ S := hsat.2.2.2.2.2.2.2.2.1 hc i a b φ h₁ h₂

/-- Projection of `IsSaturated` for $[@_1]$. -/
theorem IsSaturated.at1 (hsat : IsSaturated c S) {i j : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    (h : EntrySetHasFormula S (.at1 i (.at2 a (.at1 j φ)))) : ⟨.at1 j (.at2 a φ), false⟩ ∈ S :=
  hsat.2.2.2.2.2.2.2.2.2.1 i j a φ h

/-- Projection of `IsSaturated` for $[@_2]$. -/
theorem IsSaturated.at2 (hsat : IsSaturated c S) {i : N₁} {a b : N₂} {φ : HplFormula P N₁ N₂}
    (h : EntrySetHasFormula S (.at1 i (.at2 a (.at2 b φ)))) : ⟨.at1 i (.at2 b φ), false⟩ ∈ S :=
  hsat.2.2.2.2.2.2.2.2.2.2.1 i a b φ h

/-- Projection of `IsSaturated` for $[\neg @_1]$. -/
theorem IsSaturated.negAt1 (hsat : IsSaturated c S) {i j : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    (h : EntrySetHasFormula S (.at1 i (.at2 a (.neg (.at1 j φ))))) :
    ⟨.at1 j (.at2 a (.neg φ)), false⟩ ∈ S := hsat.2.2.2.2.2.2.2.2.2.2.2.1 i j a φ h

/-- Projection of `IsSaturated` for $[\neg @_2]$. -/
theorem IsSaturated.negAt2 (hsat : IsSaturated c S) {i : N₁} {a b : N₂} {φ : HplFormula P N₁ N₂}
    (h : EntrySetHasFormula S (.at1 i (.at2 a (.neg (.at2 b φ))))) :
    ⟨.at1 i (.at2 b (.neg φ)), false⟩ ∈ S := hsat.2.2.2.2.2.2.2.2.2.2.2.2.1 i a b φ h

/-- Projection of `IsSaturated` for $[Red_1]$. -/
theorem IsSaturated.red1 (hsat : IsSaturated c S) {i : N₁} {a : N₂} {s : HplFormula P N₁ N₂}
    (hs : IsNom1Lit s) (h : EntrySetHasFormula S (.at1 i (.at2 a s))) :
    ⟨.at1 i s, false⟩ ∈ S := hsat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i a s hs h

/-- Projection of `IsSaturated` for $[Red_2]$. -/
theorem IsSaturated.red2 (hsat : IsSaturated c S) {i : N₁} {a : N₂} {t : HplFormula P N₁ N₂}
    (ht : IsNom2Lit t) (h : EntrySetHasFormula S (.at1 i (.at2 a t))) :
    ⟨.at2 a t, false⟩ ∈ S := hsat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i a t ht h

/-- Projection of `IsSaturated` for $[\neg_1]$. -/
theorem IsSaturated.neg1 (hsat : IsSaturated c S) {i j : N₁}
    (h : EntrySetHasFormula S (.at1 i (.neg (.nom1 j)))) : ⟨.at1 j (.nom1 j), false⟩ ∈ S :=
  hsat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j h

/-- Projection of `IsSaturated` for $[\neg_2]$. -/
theorem IsSaturated.neg2 (hsat : IsSaturated c S) {a b : N₂}
    (h : EntrySetHasFormula S (.at2 a (.neg (.nom2 b)))) : ⟨.at2 b (.nom2 b), false⟩ ∈ S :=
  hsat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b h

/-- Projection of `IsSaturated` for $[Id_1]$. -/
theorem IsSaturated.id1 (hsat : IsSaturated c S) {i j : N₁} {a : N₂}
    {φ : HplFormula P N₁ N₂} {acc₁ acc₂ : Bool} (h₁ : ⟨.at1 i (.at2 a φ), acc₁⟩ ∈ S)
    (h₂ : ⟨.at1 i (.nom1 j), acc₂⟩ ∈ S) (hacc : c = .hpl ∨ (acc₁ = false ∧ acc₂ = false)) :
    ⟨.at1 j (.at2 a φ), false⟩ ∈ S :=
  hsat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j a φ acc₁ acc₂ h₁ h₂ hacc

/-- Projection of `IsSaturated` for $[Id_2]$. -/
theorem IsSaturated.id2 (hsat : IsSaturated c S) {i : N₁} {a b : N₂}
    {φ : HplFormula P N₁ N₂} {acc₁ acc₂ : Bool} (h₁ : ⟨.at1 i (.at2 a φ), acc₁⟩ ∈ S)
    (h₂ : ⟨.at2 a (.nom2 b), acc₂⟩ ∈ S) (hacc : c = .hpl ∨ (acc₁ = false ∧ acc₂ = false)) :
    ⟨.at1 i (.at2 b φ), false⟩ ∈ S :=
  hsat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i a b φ acc₁ acc₂ h₁ h₂ hacc

/-- Projection of `IsSaturated` for $[Id'_1]$. -/
theorem IsSaturated.id1' (hsat : IsSaturated c S) {i j : N₁} {s : HplFormula P N₁ N₂}
    (hs : IsNom1Lit s) (h₁ : EntrySetHasFormula S (.at1 i s))
    (h₂ : EntrySetHasFormula S (.at1 i (.nom1 j))) : ⟨.at1 j s, false⟩ ∈ S :=
  hsat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j s hs h₁ h₂

/-- Projection of `IsSaturated` for $[Id'_2]$. -/
theorem IsSaturated.id2' (hsat : IsSaturated c S) {a b : N₂} {t : HplFormula P N₁ N₂}
    (ht : IsNom2Lit t) (h₁ : EntrySetHasFormula S (.at2 a t))
    (h₂ : EntrySetHasFormula S (.at2 a (.nom2 b))) : ⟨.at2 b t, false⟩ ∈ S :=
  hsat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b t ht h₁ h₂

/-- Projection of `IsSaturated` for $[Dec]$. -/
theorem IsSaturated.dec (hsat : IsSaturated c S) (hc : c = .tabDec ∨ c = .tabDecBridge)
    {i j : N₁} {a b : N₂} (h₁ : ⟨.at1 i (.dia1 (.nom1 j)), true⟩ ∈ S)
    (h₂ : ⟨.at1 j (.at2 a (.dia2 (.nom2 b))), true⟩ ∈ S) :
    ⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩ ∈ S :=
  hsat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc i j a b h₁ h₂

/-- Projection of `IsSaturated` for $[\mathrm{Bridge}_1]$. -/
theorem IsSaturated.bridge1 (hsat : IsSaturated .tabDecBridge S) {i j k : N₁}
    (h₁ : ⟨.at1 i (.dia1 (.nom1 j)), true⟩ ∈ S)
    (h₂ : EntrySetHasFormula S (.at1 j (.nom1 k))) :
    ⟨.at1 i (.dia1 (.nom1 k)), true⟩ ∈ S :=
  hsat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl i j k h₁ h₂

/-- Admissible $[\square_1]$ saturation closure on entry sets. -/
theorem IsSaturated.box1 (hsat : IsSaturated c S) {i j : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    (hbox : EntrySetHasFormula S (.at1 i (.at2 a (.box1 φ))))
    (hacc : EntrySetHasFormula S (.at1 i (.dia1 (.nom1 j)))) :
    ⟨.at1 j (.at2 a φ), false⟩ ∈ S := by
  rw [box1_def] at hbox; exact hsat.negNeg ⟨false, hsat.negDia1 hbox hacc⟩

/-- Admissible $[\square_2]$ saturation closure on entry sets (HPL). -/
theorem IsSaturated.box2 (hsat : IsSaturated .hpl S) {i : N₁} {a b : N₂} {φ : HplFormula P N₁ N₂}
    (hbox : EntrySetHasFormula S (.at1 i (.at2 a (.box2 φ))))
    (hacc : EntrySetHasFormula S (.at2 a (.dia2 (.nom2 b)))) :
    ⟨.at1 i (.at2 b φ), false⟩ ∈ S := by
  rw [box2_def] at hbox; exact hsat.negNeg ⟨false, hsat.negDia2 hbox hacc⟩

/-- Admissible $[\square_2^d]$ saturation closure on entry sets (non-HPL calculi). -/
theorem IsSaturated.box2d (hsat : IsSaturated c S) (hc : c ≠ .hpl) {i : N₁} {a b : N₂}
    {φ : HplFormula P N₁ N₂} (hbox : EntrySetHasFormula S (.at1 i (.at2 a (.box2 φ))))
    (hacc : EntrySetHasFormula S (.at1 i (.at2 a (.dia2 (.nom2 b))))) :
    ⟨.at1 i (.at2 b φ), false⟩ ∈ S := by
  rw [box2_def] at hbox; exact hsat.negNeg ⟨false, hsat.negDia2d hc hbox hacc⟩

/-- Admissible $[\lor]$ saturation closure on entry sets. -/
theorem IsSaturated.or (hsat : IsSaturated c S) {i : N₁} {a : N₂} {φ ψ : HplFormula P N₁ N₂}
    (hor : EntrySetHasFormula S (.at1 i (.at2 a (.or φ ψ)))) :
    ⟨.at1 i (.at2 a φ), false⟩ ∈ S ∨ ⟨.at1 i (.at2 a ψ), false⟩ ∈ S := by
  rw [or_def] at hor
  exact (hsat.negAnd hor).imp (fun h ↦ hsat.negNeg ⟨false, h⟩) (fun h ↦ hsat.negNeg ⟨false, h⟩)

/-- Admissible $[\to]$ saturation closure on entry sets. -/
theorem IsSaturated.imp (hsat : IsSaturated c S) {i : N₁} {a : N₂} {φ ψ : HplFormula P N₁ N₂}
    (himp : EntrySetHasFormula S (.at1 i (.at2 a (.imp φ ψ)))) :
    ⟨.at1 i (.at2 a (.neg φ)), false⟩ ∈ S ∨ ⟨.at1 i (.at2 a ψ), false⟩ ∈ S := by
  rw [imp_def] at himp
  exact (hsat.negAnd himp).imp id (fun h ↦ hsat.negNeg ⟨false, h⟩)

end SaturationProjections

/-- Witness invariant on tableau nodes: every formula recorded in `expandedDia1` or `expandedDia2`
has its corresponding witness entries present in `nd.entries`. -/
def ExpandedDiaInv (c : HybridCalculus) (nd : TableauNode P N₁ N₂) : Prop :=
  (∀ f ∈ nd.expandedDia1, ∃ i a φ, f = .at1 i (.at2 a (.dia1 φ)) ∧
    ∃ j, ⟨.at1 i (.dia1 (.nom1 j)), true⟩ ∈ nd.entries ∧ ⟨.at1 j (.at2 a φ), false⟩ ∈ nd.entries) ∧
  (∀ f ∈ nd.expandedDia2, ∃ i a φ, f = .at1 i (.at2 a (.dia2 φ)) ∧
    ((c = .hpl ∧ ∃ b, ⟨.at2 a (.dia2 (.nom2 b)), false⟩ ∈ nd.entries ∧
        ⟨.at1 i (.at2 b φ), false⟩ ∈ nd.entries) ∨
     (c ≠ .hpl ∧ ∃ b, ⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩ ∈ nd.entries ∧
        ⟨.at1 i (.at2 b φ), false⟩ ∈ nd.entries)))

/-- Definitional expansion of `ExpandedDiaInv`. -/
lemma expandedDiaInv_def (c : HybridCalculus) (nd : TableauNode P N₁ N₂) :
    ExpandedDiaInv c nd =
      ((∀ f ∈ nd.expandedDia1, ∃ i a φ, f = .at1 i (.at2 a (.dia1 φ)) ∧
          ∃ j, ⟨.at1 i (.dia1 (.nom1 j)), true⟩ ∈ nd.entries ∧
            ⟨.at1 j (.at2 a φ), false⟩ ∈ nd.entries) ∧
        (∀ f ∈ nd.expandedDia2, ∃ i a φ, f = .at1 i (.at2 a (.dia2 φ)) ∧
          ((c = .hpl ∧ ∃ b, ⟨.at2 a (.dia2 (.nom2 b)), false⟩ ∈ nd.entries ∧
              ⟨.at1 i (.at2 b φ), false⟩ ∈ nd.entries) ∨
           (c ≠ .hpl ∧ ∃ b, ⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩ ∈ nd.entries ∧
              ⟨.at1 i (.at2 b φ), false⟩ ∈ nd.entries)))) := rfl

private lemma expandedDiaInv1_lift {nd nd' : TableauNode P N₁ N₂}
    (h1 : ∀ f ∈ nd.expandedDia1, ∃ i a φ, f = .at1 i (.at2 a (.dia1 φ)) ∧
      ∃ j, ⟨.at1 i (.dia1 (.nom1 j)), true⟩ ∈ nd.entries ∧
        ⟨.at1 j (.at2 a φ), false⟩ ∈ nd.entries)
    (hsub : ∀ e ∈ nd.entries, e ∈ nd'.entries) {f : HplFormula P N₁ N₂}
    (hf : f ∈ nd.expandedDia1) :
    ∃ i a φ, f = .at1 i (.at2 a (.dia1 φ)) ∧
      ∃ j, ⟨.at1 i (.dia1 (.nom1 j)), true⟩ ∈ nd'.entries ∧
        ⟨.at1 j (.at2 a φ), false⟩ ∈ nd'.entries := by
  rcases h1 f hf with ⟨i, a, φ, rfl, j, h1', h2'⟩
  exact ⟨i, a, φ, rfl, j, hsub _ h1', hsub _ h2'⟩

private lemma expandedDiaInv2_lift {c : HybridCalculus} {nd nd' : TableauNode P N₁ N₂}
    (h2 : ∀ f ∈ nd.expandedDia2, ∃ i a φ, f = .at1 i (.at2 a (.dia2 φ)) ∧
      ((c = .hpl ∧ ∃ b, ⟨.at2 a (.dia2 (.nom2 b)), false⟩ ∈ nd.entries ∧
          ⟨.at1 i (.at2 b φ), false⟩ ∈ nd.entries) ∨
       (c ≠ .hpl ∧ ∃ b, ⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩ ∈ nd.entries ∧
          ⟨.at1 i (.at2 b φ), false⟩ ∈ nd.entries)))
    (hsub : ∀ e ∈ nd.entries, e ∈ nd'.entries) {f : HplFormula P N₁ N₂}
    (hf : f ∈ nd.expandedDia2) :
    ∃ i a φ, f = .at1 i (.at2 a (.dia2 φ)) ∧
      ((c = .hpl ∧ ∃ b, ⟨.at2 a (.dia2 (.nom2 b)), false⟩ ∈ nd'.entries ∧
          ⟨.at1 i (.at2 b φ), false⟩ ∈ nd'.entries) ∨
       (c ≠ .hpl ∧ ∃ b, ⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩ ∈ nd'.entries ∧
          ⟨.at1 i (.at2 b φ), false⟩ ∈ nd'.entries)) := by
  rcases h2 f hf with ⟨i, a, φ, rfl, h12⟩
  exact ⟨i, a, φ, rfl, h12.imp (fun ⟨h, b, h1', h2'⟩ ↦ ⟨h, b, hsub _ h1', hsub _ h2'⟩)
    (fun ⟨h, b, h1', h2'⟩ ↦ ⟨h, b, hsub _ h1', hsub _ h2'⟩)⟩

private lemma expandedDiaInv_step {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    {ch : List (TableauNode P N₁ N₂)} (hstep : Step c nd ch) (hnd : ExpandedDiaInv c nd) :
    ∀ nd' ∈ ch, ExpandedDiaInv c nd' := by
  rw [expandedDiaInv_def] at hnd
  intro nd' hmem
  have hsub := hstep.entries_subset hmem
  rw [expandedDiaInv_def]
  cases hstep with
  | dia1 i j a φ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    refine ⟨fun f hf ↦ ?_, fun _ hf ↦ expandedDiaInv2_lift hnd.2 hsub hf⟩
    rcases List.mem_cons.mp hf with rfl | htl
    · exact ⟨i, a, φ, rfl, j, List.mem_append_right _ List.mem_cons_self,
        List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · exact expandedDiaInv1_lift hnd.1 hsub htl
  | dia2 i a b φ hc _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    refine ⟨fun _ hf ↦ expandedDiaInv1_lift hnd.1 hsub hf, fun f hf ↦ ?_⟩
    rcases List.mem_cons.mp hf with rfl | htl
    · exact ⟨i, a, φ, rfl, Or.inl ⟨hc, b, List.mem_append_right _ List.mem_cons_self,
        List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩
    · exact expandedDiaInv2_lift hnd.2 hsub htl
  | dia2d i a b φ hc _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    refine ⟨fun _ hf ↦ expandedDiaInv1_lift hnd.1 hsub hf, fun f hf ↦ ?_⟩
    rcases List.mem_cons.mp hf with rfl | htl
    · exact ⟨i, a, φ, rfl, Or.inr ⟨hc, b, List.mem_append_right _ List.mem_cons_self,
        List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩
    · exact expandedDiaInv2_lift hnd.2 hsub htl
  | negNeg _ _ _ _ _ _ | and _ _ _ _ _ _ _ | negAnd _ _ _ _ _ _ _ _
  | negDia1 _ _ _ _ _ _ _ _ _ | negDia2 _ _ _ _ _ _ _ _ _ _ | negDia2d _ _ _ _ _ _ _ _ _ _
  | at1 _ _ _ _ _ _ _ | at2 _ _ _ _ _ _ _ | negAt1 _ _ _ _ _ _ _ | negAt2 _ _ _ _ _ _ _
  | red1 _ _ _ _ _ _ _ | red2 _ _ _ _ _ _ _ | neg1 _ _ _ _ _ | neg2 _ _ _ _ _
  | id1 _ _ _ _ _ _ _ _ _ _ | id2 _ _ _ _ _ _ _ _ _ _ | id1' _ _ _ _ _ _ _ _ _
  | id2' _ _ _ _ _ _ _ _ _ | dec _ _ _ _ _ _ _ _ | bridge1 _ _ _ _ _ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;>
      exact ⟨fun _ hf ↦ expandedDiaInv1_lift hnd.1 hsub hf,
        fun _ hf ↦ expandedDiaInv2_lift hnd.2 hsub hf⟩

/-- Every node of any derivation tableau satisfies `ExpandedDiaInv`. -/
theorem expandedDiaInv_of_derivation {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T) :
    ∀ p nd, T p = some nd → ExpandedDiaInv c nd :=
  node_inv_of_derivation hT (ExpandedDiaInv c) ⟨by simp, by simp⟩
    (fun hs hm hnd ↦ expandedDiaInv_step hs hnd _ hm)

end SaturationPredicate

end HplFormula

end Papers.arxiv_2210_09630
