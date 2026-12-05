module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianping Pan, Tianyi Yu, "A Bijection
   Between K-Kohnert Diagrams and Reverse Set-Valued Tableaux", arXiv:2206.08993,
   https://arxiv.org/abs/2206.08993, DOI: https://doi.org/10.37236/11434. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.KeyPolynomial.KKohnert
public import PaperLib.Combinatorics.KeyPolynomial.KohnertTableau

/-!
# The Sharp Operator on Kohnert Diagrams

This module formalizes the $\sharp_g$ portion of Section 6 (*Two operators on Kohnert diagrams*)
of Jianping Pan and Tianyi Yu, *A bijection between $K$-Kohnert
diagrams and reverse set-valued tableaux* (`arXiv:2206.08993`,
`main.tex`, lines 2018–2894).

Following `KeyPolynomial` indexing conventions, rows are `Fin n` (`0`-indexed from bottom `0` to
top `n - 1`) and columns are `ℕ` (`0`-indexed from left `0` to right). Thus column `1` in the
paper is column `0`, column `2` is column `1`, `$[g, n]$` is `{r : Fin n | g ≤ r}`, `$(g, n]$` is
`{r : Fin n | g < r}`, `$[1, g]$` is `{r : Fin n | r ≤ g}`, and `$[k, n]$` is
`{r : Fin n | k ≤ r}`.

## Main declarations

- `replaceColZero`: single-cell replacement in column `0` preserving columns `≥ 1`.
- `sharpCandidates`, `sharpOp`, `sharpOp_eq_some_iff`, `sharpOp_isSome_imp_card_lt`: computable
  $\sharp_g$ operator on `kohnertDiagrams α`, exact membership characterization, and necessary
  row-count inequality.
- `sharpStepTwoRows`, `sharpStepFourLabel`, `sharpViolators`, `swapColZeroLabels`,
  `sharpStepFiveLoop`, `sharpAlgo_exists_of_notMem`, `isSome_sharpOp_iff`,
  `sharpOp_label_properties`, `sharpOp_label_eq`: the five-step sharp algorithm, exact
  well-definedness of $\sharp_g$, and label invariance outside `{k} ∪ [g, m]` in column `0`.
- `sharpOp_comm_of_lt_gt`, `sharpOp_comm_rev_of_lt_gt`: conditional commutativity of
  $\sharp_{g_1}$ and $\sharp_{g_2}$ when $g_1 < g_2$ and $k_2 < k_1$.

## Source correspondence

Complete coverage of Subsections 6.1–6.2 (`\label{section.flat.sharp}`, lines 2018–2520) of
`main.tex` inside `namespace Papers.arxiv_2206_08993`:
- Definition of $\sharp_g$ (lines 2027–2038): `sharpOp`, `sharpOp_eq_some_iff`.
- `\label{L: sharp well-defined0}` (lines 2043–2063): `sharpOp_isSome_imp_card_lt`.
- Sharp algorithm Steps 1–5 and its two lemmas (lines 2068–2298): `sharpStepTwoRows`,
  `sharpStepFourLabel`, `sharpStepFiveLoop`, `sharpAlgo_exists_of_notMem`.
- `\label{L: sharp well-defined}` (lines 2304–2315): `isSome_sharpOp_iff`.
- `\label{C: numbers fixed by sharp}` (lines 2317–2341): `sharpOp_label_eq`,
  `sharpOp_label_properties`.
- `\label{L: sharp commute 1}` (lines 2419–2475): `sharpOp_comm_of_lt_gt`.
- `\label{L: sharp commute 2}` (lines 2477–2519): `sharpOp_comm_rev_of_lt_gt`.

## Formalization Notes

None (see `FlatOp.lean` and `README.md#formalization-notes` for the Subsection 6.3 definition of
$\flat_k$).
-/

@[expose] public section

namespace Papers.arxiv_2206_08993

open KeyPolynomial

/-! ### Column-0 Single-Cell Replacement and Basic Properties -/

section ReplaceColZero

variable {n : ℕ}

/-- Replace cell `(old, 0)` with `(new, 0)` in column `0` of a diagram `D`, leaving all columns
`≥ 1` unchanged. -/
def replaceColZero (D : Diagram n) (old new : Fin n) : Diagram n :=
  consDiagramColZero (insert new ((diagramColSet D 0).erase old)) (shiftDiagramLeft D)

/-- Defining equation for `replaceColZero`. -/
theorem replaceColZero_def (D : Diagram n) (old new : Fin n) :
    replaceColZero D old new =
      consDiagramColZero (insert new ((diagramColSet D 0).erase old)) (shiftDiagramLeft D) := rfl

@[simp, grind =] lemma mem_replaceColZero_zero {D : Diagram n} {old new r : Fin n} :
    (r, 0) ∈ replaceColZero D old new ↔ r = new ∨ (r ≠ old ∧ (r, 0) ∈ D) := by
  simp [replaceColZero_def]

@[simp, grind =] lemma mem_replaceColZero_succ {D : Diagram n} {old new r : Fin n} {c : ℕ} :
    (r, c + 1) ∈ replaceColZero D old new ↔ (r, c + 1) ∈ D := by
  simp [replaceColZero_def]

@[simp] lemma diagramColSet_replaceColZero_zero (D : Diagram n) (old new : Fin n) :
    diagramColSet (replaceColZero D old new) 0 = insert new ((diagramColSet D 0).erase old) := by
  simp [replaceColZero_def]

@[simp] lemma diagramColSet_replaceColZero_succ (D : Diagram n) (old new : Fin n) (c : ℕ) :
    diagramColSet (replaceColZero D old new) (c + 1) = diagramColSet D (c + 1) := by
  simp [replaceColZero_def]

/-- `replaceColZero` leaves `diagramColSet D c` unchanged for every positive column `0 < c`. -/
theorem diagramColSet_replaceColZero_of_pos {D : Diagram n} {old new : Fin n} {c : ℕ}
    (hc : 0 < c) : diagramColSet (replaceColZero D old new) c = diagramColSet D c := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  exact diagramColSet_replaceColZero_succ D old new c'

@[simp] lemma shiftDiagramLeft_replaceColZero (D : Diagram n) (old new : Fin n) :
    shiftDiagramLeft (replaceColZero D old new) = shiftDiagramLeft D := by
  simp [replaceColZero_def]

@[simp] lemma replaceColZero_self {D : Diagram n} {r : Fin n} (hr : r ∈ diagramColSet D 0) :
    replaceColZero D r r = D := by
  rw [replaceColZero_def, Finset.insert_erase hr, consDiagramColZero_diagramColSet_shiftDiagramLeft]

/-- Replacing `old` by `new` and then `new` back by `old` recovers `D` when
`old ∈ diagramColSet D 0` and `new ∉ diagramColSet D 0`. -/
theorem replaceColZero_cancel {D : Diagram n} {old new : Fin n}
    (hold : old ∈ diagramColSet D 0) (hnew : new ∉ diagramColSet D 0) :
    replaceColZero (replaceColZero D old new) new old = D := by
  rw [replaceColZero_def, diagramColSet_replaceColZero_zero, shiftDiagramLeft_replaceColZero,
    Finset.erase_insert (fun hm ↦ hnew (Finset.mem_of_mem_erase hm)),
    Finset.insert_erase hold, consDiagramColZero_diagramColSet_shiftDiagramLeft]

/-- Two column-`0` single-cell replacements commute whenever neither insertion collides with the
other's erasure. -/
theorem replaceColZero_comm {D : Diagram n} {a₁ b₁ a₂ b₂ : Fin n}
    (ha₁b₂ : a₁ ≠ b₂) (hb₁a₂ : b₁ ≠ a₂) :
    replaceColZero (replaceColZero D a₁ b₁) a₂ b₂ =
      replaceColZero (replaceColZero D a₂ b₂) a₁ b₁ := by
  ext ⟨r, c⟩
  cases c with
  | zero => simp only [mem_replaceColZero_zero]; grind
  | succ _ => simp

end ReplaceColZero

/-! ### The $\sharp_g$ Operator and Lemma `L: sharp well-defined0` -/

section SharpOpDef

variable {n : ℕ}

/-- Generic characterization of an extremal column-0 single-cell replacement operator. -/
theorem extremal_op_eq_some_iff {α : Fin n → ℕ} {S : Finset (Fin n)}
    {D D' : Diagram n} {x y : Fin n} {Rel : Fin n → Fin n → Prop}
    {pick : S.Nonempty → Fin n}
    (hpick_mem : ∀ h, pick h ∈ S)
    (hpick_ext : ∀ (h : S.Nonempty) (r : Fin n), r ∈ S → ¬ Rel (pick h) r)
    (huniq : ∀ a b : Fin n, ¬ Rel a b → ¬ Rel b a → a = b)
    (hS : ∀ r, r ∈ S ↔ r ∈ diagramColSet D 0 ∧ ¬ Rel x r ∧
      replaceColZero D r x ∈ kohnertDiagrams α) :
    (if (kohnertLabel α D).isSome then
      if h : S.Nonempty then some (replaceColZero D (pick h) x, pick h) else none
    else none) = some (D', y) ↔
      D ∈ kohnertDiagrams α ∧ y ∈ diagramColSet D 0 ∧ ¬ Rel x y ∧ D' = replaceColZero D y x ∧
        D' ∈ kohnertDiagrams α ∧
        ∀ r ∈ diagramColSet D 0, Rel y r → ¬ Rel x r →
          replaceColZero D r x ∉ kohnertDiagrams α := by
  by_cases hD : D ∈ kohnertDiagrams α
  · simp only [isSome_kohnertLabel_iff.mpr hD, ↓reduceIte, hD, true_and]
    refine ⟨fun h ↦ ?_, fun ⟨hyD, hxy, hD', hmem', hopt⟩ ↦ ?_⟩
    · split_ifs at h with hne
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      rcases (hS _).mp (hpick_mem hne) with ⟨hyD, hxy, hmem'⟩
      exact ⟨hyD, hxy, rfl, hmem', fun r hrD hyr hxr hmemr ↦
        hpick_ext hne r ((hS r).mpr ⟨hrD, hxr, hmemr⟩) hyr⟩
    · subst hD'
      have hyS : y ∈ S := (hS y).mpr ⟨hyD, hxy, hmem'⟩
      have hne : S.Nonempty := ⟨y, hyS⟩
      have hpick_eq : pick hne = y := huniq _ _
        (hpick_ext hne y hyS)
        (fun hlt ↦ hopt _ ((hS _).mp (hpick_mem hne)).1 hlt
          ((hS _).mp (hpick_mem hne)).2.1 ((hS _).mp (hpick_mem hne)).2.2)
      simp [hne, hpick_eq]
  · simp [hD, show ¬ (kohnertLabel α D).isSome by simpa using hD]

/-- The candidate row set
`{k ∈ diagramColSet D 0 | k ≤ g ∧ replaceColZero D k g ∈ kohnertDiagrams α}` checked computably via
`(kohnertLabel α _).isSome`. -/
def sharpCandidates (α : Fin n → ℕ) (g : Fin n) (D : Diagram n) : Finset (Fin n) :=
  (diagramColSet D 0).filter fun k ↦ k ≤ g ∧ (kohnertLabel α (replaceColZero D k g)).isSome

/-- Defining equation for `sharpCandidates`. -/
theorem sharpCandidates_def (α : Fin n → ℕ) (g : Fin n) (D : Diagram n) :
    sharpCandidates α g D =
      (diagramColSet D 0).filter fun k ↦
        k ≤ g ∧ (kohnertLabel α (replaceColZero D k g)).isSome := rfl

@[simp, grind =] lemma mem_sharpCandidates_iff {α : Fin n → ℕ} {g : Fin n} {D : Diagram n}
    {k : Fin n} :
    k ∈ sharpCandidates α g D ↔
      k ∈ diagramColSet D 0 ∧ k ≤ g ∧ replaceColZero D k g ∈ kohnertDiagrams α := by
  simp [sharpCandidates_def]

/-- The $\sharp_g$ operator on Kohnert diagrams of weak composition `α`. For
`D ∈ kohnertDiagrams α`, finds the largest `k ∈ diagramColSet D 0` with `k ≤ g` such that
`replaceColZero D k g` remains in `kohnertDiagrams α`, returning `some (replaceColZero D k g, k)` if
such `k` exists and `none` otherwise (including when `D ∉ kohnertDiagrams α`). -/
def sharpOp (α : Fin n → ℕ) (g : Fin n) (D : Diagram n) : Option (Diagram n × Fin n) :=
  if (kohnertLabel α D).isSome then
    let S := sharpCandidates α g D
    if h : S.Nonempty then some (replaceColZero D (S.max' h) g, S.max' h) else none
  else none

/-- Defining equation for `sharpOp`. -/
theorem sharpOp_def (α : Fin n → ℕ) (g : Fin n) (D : Diagram n) :
    sharpOp α g D =
      if (kohnertLabel α D).isSome then
        let S := sharpCandidates α g D
        if h : S.Nonempty then
          let k := S.max' h
          some (replaceColZero D k g, k)
        else none
      else none := rfl

/-- Exact characterization of `sharpOp α g D = some (D', k)`: `D` and `D' = replaceColZero D k g`
both belong to `kohnertDiagrams α`, `k ∈ diagramColSet D 0` satisfies `k ≤ g`, and `k` is the
largest such row in `diagramColSet D 0`. -/
theorem sharpOp_eq_some_iff {α : Fin n → ℕ} {g : Fin n} {D D' : Diagram n} {k : Fin n} :
    sharpOp α g D = some (D', k) ↔
      D ∈ kohnertDiagrams α ∧ k ∈ diagramColSet D 0 ∧ k ≤ g ∧ D' = replaceColZero D k g ∧
        D' ∈ kohnertDiagrams α ∧
        ∀ r ∈ diagramColSet D 0, k < r → r ≤ g → replaceColZero D r g ∉ kohnertDiagrams α := by
  rw [sharpOp_def]
  simpa only [not_lt] using extremal_op_eq_some_iff (S := sharpCandidates α g D) (D := D)
    (D' := D') (x := g) (y := k) (Rel := (· < ·)) (pick := Finset.max' _)
    (fun h ↦ Finset.max'_mem _ h) (fun h r hr ↦ not_lt_of_ge (Finset.le_max' _ r hr))
    (fun a b h1 h2 ↦ le_antisymm (le_of_not_gt h2) (le_of_not_gt h1))
    (fun r ↦ by simpa only [not_lt] using mem_sharpCandidates_iff)

/-- If `D ∈ kohnertDiagrams α` and `g ∈ diagramColSet D 0`, then `sharpOp α g D = some (D, g)`. -/
theorem sharpOp_of_mem_colZero {α : Fin n → ℕ} {g : Fin n} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) (hg : g ∈ diagramColSet D 0) :
    sharpOp α g D = some (D, g) :=
  sharpOp_eq_some_iff.mpr ⟨hD, hg, le_rfl, (replaceColZero_self hg).symm, hD,
    fun _ _ hgt hle ↦ absurd (lt_of_lt_of_le hgt hle) (lt_irrefl g)⟩

/-- If `sharpOp α g D = some (D', k)`, then `g ∈ diagramColSet D' 0`. -/
theorem mem_colZero_of_sharpOp {α : Fin n → ℕ} {g : Fin n} {D D' : Diagram n} {k : Fin n}
    (h : sharpOp α g D = some (D', k)) : g ∈ diagramColSet D' 0 := by
  rcases sharpOp_eq_some_iff.mp h with ⟨_, _, _, rfl, _, _⟩; simp

/-- If `sharpOp α g D = some (D', k)` and `g ∉ diagramColSet D 0`, then `k < g` and
`k ∉ diagramColSet D' 0`. -/
theorem lt_and_notMem_colZero_of_sharpOp {α : Fin n → ℕ} {g : Fin n} {D D' : Diagram n}
    {k : Fin n} (h : sharpOp α g D = some (D', k)) (hg : g ∉ diagramColSet D 0) :
    k < g ∧ k ∉ diagramColSet D' 0 := by
  rcases sharpOp_eq_some_iff.mp h with ⟨_, hkD, hkg, rfl, _, _⟩
  have hne : k ≠ g := fun heq ↦ hg (heq ▸ hkD)
  exact ⟨lt_of_le_of_ne hkg hne, by simp [hne]⟩

/-- Necessary condition for `sharpOp α g D` to be defined: if `(sharpOp α g D).isSome`, then
column `0` of `D` has strictly fewer cells strictly above row `g` than there are indices `r ≥ g`
in the support of `α`. -/
theorem sharpOp_isSome_imp_card_lt {α : Fin n → ℕ} {g : Fin n} {D : Diagram n}
    (hs : (sharpOp α g D).isSome) :
    ((diagramColSet D 0).filter (g < ·)).card <
      (Finset.univ.filter fun r : Fin n ↦ g ≤ r ∧ 0 < α r).card := by
  rcases Option.isSome_iff_exists.mp hs with ⟨⟨D', k⟩, hsharp⟩
  rcases sharpOp_eq_some_iff.mp hsharp with ⟨_, _, hkg, rfl, hD', _⟩
  let T' := kohnertDiagramsEquivKohnertTableaux α ⟨replaceColZero D k g, hD'⟩
  have hle : ((diagramColSet (replaceColZero D k g) 0).filter (g ≤ ·)).card ≤
      (Finset.univ.filter fun r : Fin n ↦ g ≤ r ∧ 0 < α r).card := by
    simpa [T'] using T'.card_diagramColSet_filter_ge_le 0 g
  have hset : (diagramColSet (replaceColZero D k g) 0).filter (g ≤ ·) =
      insert g ((diagramColSet D 0).filter (g < ·)) := by
    ext r; simp only [diagramColSet_replaceColZero_zero, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_erase]
    exact ⟨fun ⟨h1, hgr⟩ ↦ h1.elim Or.inl fun ⟨_, hrD⟩ ↦
      (eq_or_lt_of_le hgr).elim (fun h ↦ Or.inl h.symm) (fun hgt ↦ Or.inr ⟨hrD, hgt⟩),
      fun h ↦ h.elim (fun hr ↦ ⟨Or.inl hr, hr.symm.le⟩) fun ⟨hrD, hgt⟩ ↦
        ⟨Or.inr ⟨(lt_of_le_of_lt hkg hgt).ne', hrD⟩, hgt.le⟩⟩
  rw [hset, Finset.card_insert_of_notMem (by simp)] at hle
  exact Nat.lt_of_succ_le hle

end SharpOpDef

/-! ### The Sharp Algorithm, Well-Definedness, and Fixed Labels -/

section SharpAlgorithm

variable {n : ℕ}

/-- A labeled cell in column `0` of `T` belongs to `diagramColSet D 0`. -/
theorem mem_colZero_of_label {α : Fin n → ℕ} {T : KohnertTableau α} {D : Diagram n}
    (hTD : T.diagram = D) {r i : Fin n} (h : T.label r 0 = some i) : r ∈ diagramColSet D 0 :=
  hTD ▸ mem_diagramColSet_iff.mpr (T.mem_diagram_of_label_eq_some h)

/-- Preimage cardinality of `T.placement · c` over a subset `R` of column `c`. -/
theorem card_placement_preimage_eq {α : Fin n → ℕ} (T : KohnertTableau α) {c : ℕ}
    {R : Finset (Fin n)} (hR : R ⊆ diagramColSet T.diagram c) :
    (Finset.univ.filter fun i : Fin n ↦ c < α i ∧ T.placement i c ∈ R).card = R.card :=
  Finset.card_bij (fun i _ ↦ T.placement i c) (fun _ hi ↦ (Finset.mem_filter.mp hi).2.2)
    (fun i₁ h₁ i₂ h₂ heq ↦ T.isKohnertPlacement_placement.2.2.1 c i₁ i₂
      (Finset.mem_filter.mp h₁).2.1 (Finset.mem_filter.mp h₂).2.1 heq)
    fun r hr ↦ by
      rcases T.isKohnertPlacement_placement.2.1 (r, c) (mem_diagramColSet_iff.mp (hR hr)) with
        ⟨i, hci, hpli⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci, hpli.symm ▸ hr⟩, hpli⟩

private lemma card_placement_image_eq {α : Fin n → ℕ} (T : KohnertTableau α) {c : ℕ}
    (U : Finset (Fin n)) (hU : ∀ i ∈ U, c < α i) :
    (U.image fun i ↦ T.placement i c).card = U.card :=
  Finset.card_image_of_injOn fun i₁ h₁ i₂ h₂ ↦
    T.isKohnertPlacement_placement.2.2.1 c i₁ i₂ (hU i₁ h₁) (hU i₂ h₂)

/-- Move the label `m` in column `0` from `old` to `new` in a partial cell labeling `L`. -/
def moveColZeroCell (L : Fin n → ℕ → Option (Fin n)) (old new m : Fin n)
    (r : Fin n) (c : ℕ) : Option (Fin n) :=
  if c = 0 then if r = new then some m else if r = old then none else L r 0 else L r c

/-- Defining equation for `moveColZeroCell`. -/
theorem moveColZeroCell_def (L : Fin n → ℕ → Option (Fin n)) (old new m : Fin n)
    (r : Fin n) (c : ℕ) :
    moveColZeroCell L old new m r c =
      if c = 0 then if r = new then some m else if r = old then none else L r 0 else L r c :=
  rfl

/-- Case split on a column-`0` entry of `moveColZeroCell`. -/
theorem moveColZeroCell_cases {L : Fin n → ℕ → Option (Fin n)} {old new m r i : Fin n}
    (hne : old ≠ new) (h : moveColZeroCell L old new m r 0 = some i) :
    (r = new ∧ i = m) ∨ (r ≠ new ∧ r ≠ old ∧ L r 0 = some i) := by
  simp only [moveColZeroCell, ↓reduceIte] at h
  rcases eq_or_ne r new with rfl | h1
  · simp only [↓reduceIte, Option.some.injEq] at h; exact Or.inl ⟨rfl, h.symm⟩
  · rcases eq_or_ne r old with rfl | h2
    · simp [h1] at h
    · simp only [h1, h2, ↓reduceIte] at h; exact Or.inr ⟨h1, h2, h⟩

/-- Verification of the first four `KohnertTableau` axioms for `moveColZeroCell`. -/
theorem moveColZeroCell_first_three {α : Fin n → ℕ} (T : KohnertTableau α)
    {old new m : Fin n} (hold : old ∈ diagramColSet T.diagram 0)
    (hnew_not : new ∉ diagramColSet T.diagram 0) (hm_lbl : T.label old 0 = some m)
    (hnew_le_m : new ≤ m) (hweak_new : ∀ r' : Fin n, T.label r' 1 = some m → r' ≤ new) :
    let L := moveColZeroCell T.label old new m
    (∀ (r : Fin n) (c : ℕ), (L r c).isSome ↔ (r, c) ∈ replaceColZero T.diagram old new) ∧
    (∀ (c : ℕ) (i : Fin n), (c < α i ↔ ∃ r : Fin n, L r c = some i) ∧
      (∀ r₁ r₂ : Fin n, L r₁ c = some i → L r₂ c = some i → r₁ = r₂)) ∧
    (∀ (r : Fin n) (c : ℕ) (i : Fin n), L r c = some i → r ≤ i) ∧
    (∀ (r r' : Fin n) (c : ℕ) (i : Fin n), L r c = some i → L r' (c + 1) = some i → r' ≤ r) := by
  dsimp only
  have hne : old ≠ new := fun heq ↦ hnew_not (heq ▸ hold)
  have hnew_none : T.label new 0 = none :=
    (T.label_eq_none_iff new 0).mpr (mt mem_diagramColSet_iff.mpr hnew_not)
  have hcases := fun {r i : Fin n} ↦ @moveColZeroCell_cases n T.label old new m r i hne
  refine ⟨fun r c ↦ ?_, fun c i ↦ ?_, fun r c i hl ↦ ?_, fun r r' c i hl hl' ↦ ?_⟩
  · cases c with
    | zero =>
      rcases eq_or_ne r new with rfl | h1 <;> [simp [moveColZeroCell];
        rcases eq_or_ne r old with rfl | h2 <;> [simp [moveColZeroCell, h1];
          simp [moveColZeroCell, h1, h2, T.isSome_label_iff]]]
    | succ _ => exact (T.isSome_label_iff r _).trans mem_replaceColZero_succ.symm
  · cases c with
    | zero =>
      refine ⟨⟨fun hi0 ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩, fun r₁ r₂ h₁ h₂ ↦ ?_⟩
      · rcases eq_or_ne i m with rfl | him
        · exact ⟨new, by simp [moveColZeroCell]⟩
        · rcases T.exists_row_of_lt hi0 with ⟨r, hr⟩
          have hrn : r ≠ new := fun h ↦ by rw [h, hnew_none] at hr; cases hr
          have hro : r ≠ old := fun h ↦ him (Option.some.inj ((h ▸ hr).symm.trans hm_lbl))
          exact ⟨r, by simp [moveColZeroCell, hrn, hro, hr]⟩
      · rcases hcases hr with ⟨_, rfl⟩ | ⟨_, _, h⟩ <;> exact T.lt_apply_of_label_eq_some ‹_›
      · rcases hcases h₁ with ⟨rfl, rfl⟩ | ⟨_, h1o, hl1⟩ <;>
          rcases hcases h₂ with ⟨h2n, h2i⟩ | ⟨_, h2o, hl2⟩
        · exact h2n.symm
        · exact absurd (T.row_unique hl2 hm_lbl) h2o
        · exact absurd (T.row_unique hl1 (h2i ▸ hm_lbl)) h1o
        · exact T.row_unique hl1 hl2
    | succ c => simpa [moveColZeroCell] using T.col_content' (c + 1) i
  · cases c with
    | zero => rcases hcases hl with ⟨rfl, rfl⟩ | ⟨_, _, h⟩ <;>
        [exact hnew_le_m; exact T.entry_ge_row h]
    | succ _ => exact T.entry_ge_row hl
  · cases c with
    | zero => rcases hcases hl with ⟨rfl, rfl⟩ | ⟨_, _, h⟩ <;>
        [exact hweak_new r' hl'; exact T.row_weak_col h hl']
    | succ _ => exact T.row_weak_col hl hl'

private def IsSharpFilling (α : Fin n → ℕ) (D' : Diagram n) (m : Fin n)
    (L : Fin n → ℕ → Option (Fin n)) : Prop :=
  (∀ (r : Fin n) (c : ℕ), (L r c).isSome ↔ (r, c) ∈ D') ∧
  (∀ (c : ℕ) (i : Fin n), (c < α i ↔ ∃ r : Fin n, L r c = some i) ∧
    (∀ r₁ r₂ : Fin n, L r₁ c = some i → L r₂ c = some i → r₁ = r₂)) ∧
  (∀ (r : Fin n) (c : ℕ) (i : Fin n), L r c = some i → r ≤ i) ∧
  (∀ (r r' : Fin n) (c : ℕ) (i : Fin n), L r c = some i → L r' (c + 1) = some i → r' ≤ r) ∧
  (∀ (r₁ r₂ : Fin n) (c : ℕ) (i j : Fin n),
    i < j → r₂ < r₁ → L r₁ c = some i → L r₂ c = some j →
      (c = 0 ∧ j = m) ∨ (∃ r' : Fin n, r₂ < r' ∧ L r' (c + 1) = some i))

/-- Rows weakly below `g` in column `0` of `T` whose label is weakly above `g` (Step 2 of the sharp
algorithm). -/
def sharpStepTwoRows {α : Fin n → ℕ} (T : KohnertTableau α) (g : Fin n) : Finset (Fin n) :=
  (diagramColSet T.diagram 0).filter fun r ↦ r ≤ g ∧ ∃ m : Fin n, g ≤ m ∧ T.label r 0 = some m

/-- Defining equation for `sharpStepTwoRows`. -/
theorem sharpStepTwoRows_def {α : Fin n → ℕ} (T : KohnertTableau α) (g : Fin n) :
    sharpStepTwoRows T g =
      (diagramColSet T.diagram 0).filter fun r ↦
        r ≤ g ∧ ∃ m : Fin n, g ≤ m ∧ T.label r 0 = some m := rfl

/-- When column `0` of `T.diagram` has strictly fewer cells strictly above `g` than indices `i ≥ g`
with `0 < α i`, `sharpStepTwoRows T g` is nonempty. -/
theorem sharpStepTwoRows_nonempty {α : Fin n → ℕ} (T : KohnertTableau α) {g : Fin n}
    (hcard : ((diagramColSet T.diagram 0).filter (g < ·)).card <
      (Finset.univ.filter fun i : Fin n ↦ g ≤ i ∧ 0 < α i).card) :
    (sharpStepTwoRows T g).Nonempty := by
  let U := Finset.univ.filter fun i : Fin n ↦ g ≤ i ∧ 0 < α i
  have hcard_img : (U.image fun i ↦ T.placement i 0).card = U.card :=
    card_placement_image_eq T U fun _ hi ↦ (Finset.mem_filter.mp hi).2.2
  have hnot_sub : ¬ U.image (fun i ↦ T.placement i 0) ⊆
      (diagramColSet T.diagram 0).filter (g < ·) := fun hsub ↦
    not_le_of_gt hcard (hcard_img ▸ Finset.card_le_card hsub)
  rcases Finset.not_subset.mp hnot_sub with ⟨_, hr_img, hr_not⟩
  rcases Finset.mem_image.mp hr_img with ⟨m, hmU, rfl⟩
  rcases (Finset.mem_filter.mp hmU).2 with ⟨hgm, hm0⟩
  have hrD := mem_colZero_of_label rfl (T.label_placement_of_lt hm0)
  exact ⟨T.placement m 0, Finset.mem_filter.mpr
    ⟨hrD, le_of_not_gt fun hgt ↦ hr_not (Finset.mem_filter.mpr ⟨hrD, hgt⟩),
      m, hgm, T.label_placement_of_lt hm0⟩⟩

/-- Step 4 of the sharp algorithm: move label `m` from `(k, 0)` to `(g, 0)` in `T.label`. -/
def sharpStepFourLabel {α : Fin n → ℕ} (T : KohnertTableau α) (k g m : Fin n)
    (r : Fin n) (c : ℕ) : Option (Fin n) :=
  if c = 0 then if r = g then some m else if r = k then none else T.label r 0 else T.label r c

/-- Defining equation for `sharpStepFourLabel`. -/
theorem sharpStepFourLabel_def {α : Fin n → ℕ} (T : KohnertTableau α) (k g m : Fin n)
    (r : Fin n) (c : ℕ) :
    sharpStepFourLabel T k g m r c =
      if c = 0 then if r = g then some m else if r = k then none else T.label r 0
      else T.label r c := rfl

private lemma isSharpFilling_stepFour {α : Fin n → ℕ} (T : KohnertTableau α) {k g m : Fin n}
    (hk_mem : k ∈ sharpStepTwoRows T g) (hk_max : ∀ r ∈ sharpStepTwoRows T g, r ≤ k)
    (hkm : T.label k 0 = some m) (hg_notMem : g ∉ diagramColSet T.diagram 0) :
    IsSharpFilling α (replaceColZero T.diagram k g) m (sharpStepFourLabel T k g m) := by
  change IsSharpFilling α (replaceColZero T.diagram k g) m (moveColZeroCell T.label k g m)
  rcases Finset.mem_filter.mp hk_mem with ⟨hkD, hkg, m', hgm', hkm'⟩
  obtain rfl : m = m' := Option.some.inj (hkm.symm.trans hkm')
  have hkg_ne : k ≠ g := fun heq ↦ hg_notMem (heq ▸ hkD)
  obtain ⟨h1, h2, h3, h4⟩ := moveColZeroCell_first_three T hkD hg_notMem hkm hgm'
    (fun r' hlbl1 ↦ (T.row_weak_col hkm hlbl1).trans hkg)
  refine ⟨h1, h2, h3, h4, fun r₁ r₂ c i j hij hr21 hl₁ hl₂ ↦ ?_⟩
  cases c with
  | zero =>
    by_cases hno : ∃ r' : Fin n, r₂ < r' ∧ T.label r' 1 = some i
    · exact Or.inr hno
    · left; refine ⟨rfl, ?_⟩
      rcases moveColZeroCell_cases hkg_ne hl₂ with ⟨_, rfl⟩ | ⟨_, h2k, hl2⟩
      · rfl
      · rcases moveColZeroCell_cases hkg_ne hl₁ with ⟨h1g, rfl⟩ | ⟨_, _, hl1⟩
        · rcases lt_trichotomy r₂ k with hr₂k | hr₂k | hkr₂
          · exact absurd (T.inversion_above hij hr₂k hkm hl2) hno
          · exact absurd hr₂k h2k
          · exact absurd (hk_max r₂ (Finset.mem_filter.mpr ⟨mem_colZero_of_label rfl hl2,
              (h1g ▸ hr21).le, j, hgm'.trans hij.le, hl2⟩)) (not_le_of_gt hkr₂)
        · exact absurd (T.inversion_above hij hr21 hl1 hl2) hno
  | succ _ => exact Or.inr (T.inversion_above hij hr21 hl₁ hl₂)

/-- The set of labels `u < m` in column `0` above `rm` that violate condition 4 with `m` at `rm`
(Step 5 of the sharp algorithm). -/
def sharpViolators (L : Fin n → ℕ → Option (Fin n)) (m rm : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n ↦
    u < m ∧ (∃ ru : Fin n, rm < ru ∧ L ru 0 = some u) ∧ ∀ r' : Fin n, rm < r' → L r' 1 ≠ some u

/-- Swap the labels at `(rm, 0)` and `(ru, 0)` in `L`. -/
def swapColZeroLabels (L : Fin n → ℕ → Option (Fin n)) (rm ru m u : Fin n)
    (r : Fin n) (c : ℕ) : Option (Fin n) :=
  if c = 0 then if r = rm then some u else if r = ru then some m else L r 0 else L r c

private lemma swapColZeroLabels_cases {L : Fin n → ℕ → Option (Fin n)} {rm ru m u r i : Fin n}
    (h : swapColZeroLabels L rm ru m u r 0 = some i) :
    (r = rm ∧ i = u) ∨ (r = ru ∧ i = m) ∨ (r ≠ rm ∧ r ≠ ru ∧ L r 0 = some i) := by
  simp only [swapColZeroLabels, ↓reduceIte] at h
  split_ifs at h with h1 h2
  · cases h; exact Or.inl ⟨h1, rfl⟩
  · cases h; exact Or.inr (Or.inl ⟨h2, rfl⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, h⟩)

private lemma isSharpFilling_swap {α : Fin n → ℕ} {D' : Diagram n} {m rm ru u : Fin n}
    {L : Fin n → ℕ → Option (Fin n)} (hL : IsSharpFilling α D' m L) (hrm : L rm 0 = some m)
    (hu_mem : u ∈ sharpViolators L m rm) (hu_min : ∀ v ∈ sharpViolators L m rm, u ≤ v)
    (hru : L ru 0 = some u) (hrm_lt_ru : rm < ru) :
    IsSharpFilling α D' m (swapColZeroLabels L rm ru m u) := by
  rcases hL with ⟨hsome, hcont, hge, hweak, hinv⟩
  rcases (Finset.mem_filter.mp hu_mem).2 with ⟨hum, _, hu_no1⟩
  have hru_ne : ru ≠ rm := hrm_lt_ru.ne'
  have hcases := fun {r i : Fin n} ↦ @swapColZeroLabels_cases n L rm ru m u r i
  refine ⟨fun r c ↦ ?_, fun c i ↦ ?_, fun r c i hl ↦ ?_, fun r r' c i hl hl' ↦ ?_,
    fun r₁ r₂ c i j hij hr21 h₁ h₂ ↦ ?_⟩
  · cases c with
    | zero =>
      rcases eq_or_ne r rm with rfl | h1
      · simp [swapColZeroLabels, ← hsome _ 0, hrm]
      · rcases eq_or_ne r ru with rfl | h2
        · simp [swapColZeroLabels, hru_ne, ← hsome _ 0, hru]
        · simp [swapColZeroLabels, h1, h2, hsome r 0]
    | succ c => exact hsome r (c + 1)
  · cases c with
    | zero =>
      refine ⟨⟨fun hi0 ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩, fun r₁ r₂ h₁ h₂ ↦ ?_⟩
      · rcases eq_or_ne i u with rfl | hiu
        · exact ⟨rm, by simp [swapColZeroLabels]⟩
        · rcases eq_or_ne i m with rfl | him
          · exact ⟨ru, by simp [swapColZeroLabels, hru_ne]⟩
          · rcases (hcont 0 i).1.mp hi0 with ⟨r, hr⟩
            have h1 : r ≠ rm := fun h ↦ him (Option.some.inj ((h ▸ hr).symm.trans hrm))
            have h2 : r ≠ ru := fun h ↦ hiu (Option.some.inj ((h ▸ hr).symm.trans hru))
            exact ⟨r, by simp [swapColZeroLabels, h1, h2, hr]⟩
      · rcases hcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hr⟩
        · exact (hcont 0 _).1.mpr ⟨ru, hru⟩
        · exact (hcont 0 _).1.mpr ⟨rm, hrm⟩
        · exact (hcont 0 _).1.mpr ⟨r, hr⟩
      · rcases hcases h₁ with ⟨h1r, h1i⟩ | ⟨h1r, h1i⟩ | ⟨h1m, h1u, hl1⟩ <;>
          rcases hcases h₂ with ⟨h2r, h2i⟩ | ⟨h2r, h2i⟩ | ⟨h2m, h2u, hl2⟩
        · exact h1r.trans h2r.symm
        · exact absurd (h1i.symm.trans h2i) hum.ne
        · exact absurd ((hcont 0 u).2 r₂ ru (h1i ▸ hl2) hru) h2u
        · exact absurd (h2i.symm.trans h1i) hum.ne
        · exact h1r.trans h2r.symm
        · exact absurd ((hcont 0 m).2 r₂ rm (h1i ▸ hl2) hrm) h2m
        · exact absurd ((hcont 0 u).2 r₁ ru (h2i ▸ hl1) hru) h1u
        · exact absurd ((hcont 0 m).2 r₁ rm (h2i ▸ hl1) hrm) h1m
        · exact (hcont 0 i).2 r₁ r₂ hl1 hl2
    | succ c => exact hcont (c + 1) i
  · cases c with
    | zero => rcases hcases hl with ⟨hr_eq, hi_eq⟩ | ⟨hr_eq, hi_eq⟩ | ⟨_, _, h⟩ <;>
        [exact hr_eq ▸ hi_eq ▸ (hrm_lt_ru.le.trans (hge ru 0 u hru));
          exact hr_eq ▸ hi_eq ▸ ((hge ru 0 u hru).trans hum.le); exact hge r 0 i h]
    | succ c => exact hge r (c + 1) i hl
  · cases c with
    | zero =>
      rcases hcases hl with ⟨hr_eq, hi_eq⟩ | ⟨hr_eq, hi_eq⟩ | ⟨_, _, h⟩
      · rw [hr_eq]; by_contra hgt; exact hu_no1 r' (lt_of_not_ge hgt) (hi_eq ▸ hl')
      · rw [hr_eq]; exact (hweak rm r' 0 m hrm (hi_eq ▸ hl')).trans hrm_lt_ru.le
      · exact hweak r r' 0 i h hl'
    | succ c => exact hweak r r' (c + 1) i hl hl'
  · cases c with
    | zero =>
      by_cases hno : ∃ r' : Fin n, r₂ < r' ∧ L r' 1 = some i
      · exact Or.inr hno
      · left; refine ⟨rfl, ?_⟩
        rcases hcases h₂ with ⟨h2r, h2j⟩ | ⟨_, h2j⟩ | ⟨h2m, _, hl2⟩
        · rcases hcases h₁ with ⟨h1m, _⟩ | ⟨_, h1i⟩ | ⟨_, _, hl1⟩
          · exact absurd (h1m.trans h2r.symm) hr21.ne'
          · exact absurd (h1i ▸ h2j ▸ hij) (not_lt_of_gt hum)
          · exact absurd (hu_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
              lt_trans hij (h2j ▸ hum), ⟨r₁, h2r ▸ hr21, hl1⟩,
              fun r' hr' hl1' ↦ hno ⟨r', h2r ▸ hr', hl1'⟩⟩)) (not_le_of_gt (h2j ▸ hij))
        · exact h2j
        · have hjm : j ≠ m := fun heq ↦ h2m ((hcont 0 m).2 r₂ rm (heq ▸ hl2) hrm)
          rcases hcases h₁ with ⟨h1r, h1i⟩ | ⟨h1r, h1i⟩ | ⟨_, _, hl1⟩
          · rcases hinv ru r₂ 0 u j (h1i ▸ hij) (lt_trans (h1r ▸ hr21) hrm_lt_ru) hru hl2 with
              ⟨_, rfl⟩ | hok
            · exact absurd rfl hjm
            · exact absurd (h1i ▸ hok) hno
          · rcases lt_trichotomy r₂ rm with hr₂_lt | hr₂_eq | hr₂_gt
            · rcases hinv rm r₂ 0 m j (h1i ▸ hij) hr₂_lt hrm hl2 with ⟨_, rfl⟩ | hok
              · exact absurd rfl (h1i ▸ hij).ne'
              · exact absurd (h1i ▸ hok) hno
            · exact absurd hr₂_eq h2m
            · rcases hinv ru r₂ 0 u j (lt_trans hum (h1i ▸ hij)) (h1r ▸ hr21) hru hl2 with
                ⟨_, rfl⟩ | ⟨r', hr', hl1⟩
              · exact absurd rfl hjm
              · exact absurd hl1 (hu_no1 r' (lt_trans hr₂_gt hr'))
          · exact (hinv r₁ r₂ 0 i j hij hr21 hl1 hl2).elim And.right fun hok ↦ absurd hok hno
    | succ c =>
      rcases hinv r₁ r₂ (c + 1) i j hij hr21 h₁ h₂ with ⟨hc, _⟩ | hok
      · cases hc
      · exact Or.inr hok

/-- Iterative Step 5 loop of the sharp algorithm, indexed by fuel `n - rm`. -/
def sharpStepFiveLoop (m : Fin n) :
    ℕ → Fin n → (Fin n → ℕ → Option (Fin n)) → Fin n → ℕ → Option (Fin n)
  | 0, _, L => L
  | fuel + 1, rm, L =>
    let V := sharpViolators L m rm
    if hV : V.Nonempty then
      let u := V.min' hV
      let Urows := Finset.univ.filter fun ru : Fin n ↦ rm < ru ∧ L ru 0 = some u
      if hU : Urows.Nonempty then
        let ru := Urows.min' hU
        sharpStepFiveLoop m fuel ru (swapColZeroLabels L rm ru m u)
      else L
    else L

private lemma sharpStepFiveLoop_spec {α : Fin n → ℕ} {D' : Diagram n} {m : Fin n} :
    ∀ (fuel : ℕ) (rm : Fin n) (L : Fin n → ℕ → Option (Fin n)),
      n - rm.1 ≤ fuel → IsSharpFilling α D' m L → L rm 0 = some m →
      IsSharpFilling α D' m (sharpStepFiveLoop m fuel rm L) ∧
      (∃ rmf : Fin n, rm ≤ rmf ∧ rmf ≤ m ∧
        sharpStepFiveLoop m fuel rm L rmf 0 = some m ∧
        sharpViolators (sharpStepFiveLoop m fuel rm L) m rmf = ∅) ∧
      (∀ (r : Fin n) (c : ℕ), (0 < c ∨ r < rm ∨ m < r) →
        sharpStepFiveLoop m fuel rm L r c = L r c) ∧
      (∀ (r v : Fin n), rm ≤ r → r ≤ m → sharpStepFiveLoop m fuel rm L r 0 = some v →
        ∃ r₀ : Fin n, rm ≤ r₀ ∧ r₀ ≤ m ∧ L r₀ 0 = some v)
  | 0, rm, _, _, _, _ => absurd rm.2 (by omega)
  | fuel + 1, rm, L, hfuel, hL, hrm => by
    have hrm_le_m : rm ≤ m := hL.2.2.1 rm 0 m hrm
    rw [sharpStepFiveLoop]; dsimp only
    set V := sharpViolators L m rm
    by_cases hV : V.Nonempty
    · set u := V.min' hV
      have hu_mem : u ∈ V := Finset.min'_mem V hV
      rcases (Finset.mem_filter.mp hu_mem).2 with ⟨hum, ⟨ru₀, hrm_ru₀, hru₀⟩, _⟩
      set Urows := Finset.univ.filter fun ru : Fin n ↦ rm < ru ∧ L ru 0 = some u
      have hU : Urows.Nonempty := ⟨ru₀, Finset.mem_filter.mpr ⟨Finset.mem_univ ru₀, hrm_ru₀, hru₀⟩⟩
      set ru := Urows.min' hU
      rcases (Finset.mem_filter.mp (Finset.min'_mem Urows hU)).2 with ⟨hrm_lt_ru, hru⟩
      have hru_le_m : ru ≤ m := (hL.2.2.1 ru 0 u hru).trans hum.le
      simp only [V, hV, ↓reduceDIte, u, Urows, hU]
      set L₁ := swapColZeroLabels L rm ru m u
      have hL₁ := isSharpFilling_swap hL hrm hu_mem (fun v hv ↦ Finset.min'_le V v hv) hru hrm_lt_ru
      have hru_ne : ru ≠ rm := hrm_lt_ru.ne'
      obtain ⟨hLf, ⟨rmf, hru_rmf, hrmf_m, hLf_rmf, hV_empty⟩, hfix₁, hperm₁⟩ :=
        sharpStepFiveLoop_spec fuel ru L₁ (by omega) hL₁ (by simp [L₁, swapColZeroLabels, hru_ne])
      refine ⟨hLf, ⟨rmf, hrm_lt_ru.le.trans hru_rmf, hrmf_m, hLf_rmf, hV_empty⟩, ?_, ?_⟩
      · intro r c hcond
        have hstep : L₁ r c = L r c := by
          cases c with
          | zero =>
            rcases hcond with hc | hr_lt | hm_lt
            · exact absurd hc (lt_irrefl 0)
            · have h1 : r ≠ ru := (lt_trans hr_lt hrm_lt_ru).ne
              simp [L₁, swapColZeroLabels, hr_lt.ne, h1]
            · have h1 : r ≠ rm := (lt_of_le_of_lt hrm_le_m hm_lt).ne'
              have h2 : r ≠ ru := (lt_of_le_of_lt hru_le_m hm_lt).ne'
              simp [L₁, swapColZeroLabels, h1, h2]
          | succ _ => rfl
        exact (hfix₁ r c (hcond.elim Or.inl fun h ↦
          h.elim (fun hlt ↦ Or.inr (Or.inl (lt_trans hlt hrm_lt_ru))) (Or.inr ∘ Or.inr))).trans
            hstep
      · intro r v hrm_r hr_m hLf_v
        have hL₁_ex : ∃ r₁ : Fin n, rm ≤ r₁ ∧ r₁ ≤ m ∧ L₁ r₁ 0 = some v := by
          by_cases hlt_ru : r < ru
          · exact ⟨r, hrm_r, hr_m, (hfix₁ r 0 (Or.inr (Or.inl hlt_ru))).symm.trans hLf_v⟩
          · obtain ⟨r₁, hru_r₁, hr₁_m, hL₁_v⟩ := hperm₁ r v (le_of_not_gt hlt_ru) hr_m hLf_v
            exact ⟨r₁, hrm_lt_ru.le.trans hru_r₁, hr₁_m, hL₁_v⟩
        rcases hL₁_ex with ⟨r₁, hrm_r₁, hr₁_m, hL₁_v⟩
        rcases swapColZeroLabels_cases hL₁_v with ⟨_, hveq⟩ | ⟨_, hveq⟩ | ⟨_, _, hl1⟩
        · exact ⟨ru, hrm_lt_ru.le, hru_le_m, hveq ▸ hru⟩
        · exact ⟨rm, le_rfl, hrm_le_m, hveq ▸ hrm⟩
        · exact ⟨r₁, hrm_r₁, hr₁_m, hl1⟩
    · rw [dite_eq_right hV]
      exact ⟨hL, ⟨rm, le_rfl, hrm_le_m, hrm, Finset.not_nonempty_iff_eq_empty.mp hV⟩,
        fun _ _ _ ↦ rfl, fun r _ h1 h2 hv ↦ ⟨r, h1, h2, hv⟩⟩

private def kohnertTableauOfSharpFilling {α : Fin n → ℕ} {D' : Diagram n} {m rmf : Fin n}
    {Lf : Fin n → ℕ → Option (Fin n)} (hLf : IsSharpFilling α D' m Lf)
    (hrmf : Lf rmf 0 = some m) (hV : sharpViolators Lf m rmf = ∅) : KohnertTableau α where
  diagram := D'
  label := Lf
  isSome_iff' := hLf.1
  col_content' := hLf.2.1
  entry_ge_row' := hLf.2.2.1
  row_weak_col' := hLf.2.2.2.1
  inversion_above' := fun r₁ r₂ c i j hij hr21 h₁ h₂ ↦ by
    rcases hLf.2.2.2.2 r₁ r₂ c i j hij hr21 h₁ h₂ with ⟨rfl, rfl⟩ | hok
    · obtain rfl : r₂ = rmf := (hLf.2.1 0 j).2 r₂ rmf h₂ hrmf
      by_contra hno; push Not at hno
      exact Finset.notMem_empty i (hV ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, hij, ⟨r₁, hr21, h₁⟩, hno⟩)
    · exact hok

private lemma sharpAlgo_notMem_between_not_kohnert {α : Fin n → ℕ} {g k r : Fin n} {D : Diagram n}
    (T : KohnertTableau α) (hTD : T.diagram = D) (hg_notMem : g ∉ diagramColSet D 0)
    (hk_max : ∀ x ∈ sharpStepTwoRows T g, x ≤ k)
    (hrD : r ∈ diagramColSet D 0) (hkr : k < r) (hrg : r ≤ g) :
    replaceColZero D r g ∉ kohnertDiagrams α := by
  intro hr_mem
  have hrg_lt : r < g := lt_of_le_of_ne hrg (fun heq ↦ hg_notMem (heq ▸ hrD))
  let Tr := kohnertDiagramsEquivKohnertTableaux α ⟨replaceColZero D r g, hr_mem⟩
  have hTr_diag : Tr.diagram = replaceColZero D r g :=
    kohnertDiagramsEquivKohnertTableaux_apply_diagram α _
  have hagree_lt : ∀ x < r, Tr.label x 0 = T.label x 0 :=
    KohnertTableau.label_eq_of_lt_of_diagram_eq
      (fun x c hc ↦ let ⟨c', hc'⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
        hc' ▸ by rw [hTr_diag, hTD, mem_replaceColZero_succ])
      (fun x hx ↦ by
        rw [hTr_diag, hTD, mem_replaceColZero_zero]; simp [(lt_trans hx hrg_lt).ne, hx.ne])
  let P : Finset (Fin n) := (diagramColSet D 0).filter fun x ↦ r ≤ x ∧ x < g
  have hr_in_P : r ∈ P := Finset.mem_filter.mpr ⟨hrD, le_rfl, hrg_lt⟩
  let SP : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ 0 < α s ∧ T.placement s 0 ∈ P
  have hsub : SP.image (fun s ↦ Tr.placement s 0) ⊆ P.erase r := by
    intro _ hy; rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
    rcases (Finset.mem_filter.mp hs).2 with ⟨hs0, hplP⟩
    rcases Finset.mem_filter.mp hplP with ⟨hplD, hr_pl, hpl_lt_g⟩
    have hsg : s < g := by_contra fun hge ↦ not_le_of_gt (lt_of_lt_of_le hkr hr_pl)
      (hk_max _ (Finset.mem_filter.mpr ⟨hTD ▸ hplD, hpl_lt_g.le, s, le_of_not_gt hge,
        T.label_placement_of_lt hs0⟩))
    have hTr_lt_g : Tr.placement s 0 < g :=
      lt_of_le_of_lt (Tr.entry_ge_row (Tr.label_placement_of_lt hs0)) hsg
    have hTr_ge_r : r ≤ Tr.placement s 0 := by
      by_contra hlt_r
      have heq := hagree_lt (Tr.placement s 0) (lt_of_not_ge hlt_r)
      rw [Tr.label_placement_of_lt hs0] at heq
      exact not_le_of_gt (lt_of_not_ge hlt_r) (((T.placement_eq_iff hs0).mpr heq.symm) ▸ hr_pl)
    have hTr_mem := mem_colZero_of_label hTr_diag (Tr.label_placement_of_lt hs0)
    rw [diagramColSet_replaceColZero_zero, Finset.mem_insert, Finset.mem_erase] at hTr_mem
    rcases hTr_mem with heq_g | ⟨hne_r, hmem_D⟩
    · exact absurd heq_g hTr_lt_g.ne
    · exact Finset.mem_erase.mpr ⟨hne_r, Finset.mem_filter.mpr ⟨hmem_D, hTr_ge_r, hTr_lt_g⟩⟩
  have hle := Finset.card_le_card hsub
  rw [card_placement_image_eq Tr SP fun _ hs ↦ (Finset.mem_filter.mp hs).2.1,
    card_placement_preimage_eq T (hTD ▸ Finset.filter_subset _ _),
    Finset.card_erase_of_mem hr_in_P] at hle
  have hpos : 0 < P.card := Finset.card_pos.mpr ⟨r, hr_in_P⟩
  omega

/-- Core theorem combining both lemmas of the sharp algorithm: when `D ∈ kohnertDiagrams α`
satisfies the column-`0` strict inequality at `g` and `g ∉ diagramColSet D 0`, Step 2 selects a
largest row `k ≤ g` with label `m ≥ g`, `D' = replaceColZero D k g ∈ kohnertDiagrams α`,
`sharpOp α g D = some (D', k)`, and the labels of `D'` and `D` satisfy the exact agreement and
interval-permutation properties of Steps 4–5. -/
theorem sharpAlgo_exists_of_notMem {α : Fin n → ℕ} {g : Fin n} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α)
    (hcard : ((diagramColSet D 0).filter (g < ·)).card <
      (Finset.univ.filter fun r : Fin n ↦ g ≤ r ∧ 0 < α r).card)
    (hg_notMem : g ∉ diagramColSet D 0) :
    let T := kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩
    ∃ (k m : Fin n) (hD' : replaceColZero D k g ∈ kohnertDiagrams α),
      k ∈ sharpStepTwoRows T g ∧
      (∀ r ∈ sharpStepTwoRows T g, r ≤ k) ∧
      g ≤ m ∧
      T.label k 0 = some m ∧
      sharpOp α g D = some (replaceColZero D k g, k) ∧
      (let T' := kohnertDiagramsEquivKohnertTableaux α ⟨replaceColZero D k g, hD'⟩
       (∀ (r : Fin n) (c : ℕ), (0 < c ∨ (r < g ∧ r ≠ k) ∨ m < r) → T'.label r c = T.label r c) ∧
       (∀ (r v : Fin n), g ≤ r → r ≤ m → T'.label r 0 = some v →
         v = m ∨ ∃ r₀ : Fin n, g ≤ r₀ ∧ r₀ ≤ m ∧ T.label r₀ 0 = some v)) := by
  intro T
  have hTD : T.diagram = D := kohnertDiagramsEquivKohnertTableaux_apply_diagram α ⟨D, hD⟩
  have hne : (sharpStepTwoRows T g).Nonempty :=
    sharpStepTwoRows_nonempty T (by simpa [hTD] using hcard)
  let k := (sharpStepTwoRows T g).max' hne
  have hk_mem : k ∈ sharpStepTwoRows T g := Finset.max'_mem _ hne
  have hk_max : ∀ r ∈ sharpStepTwoRows T g, r ≤ k := fun r hr ↦ Finset.le_max' _ r hr
  rcases Finset.mem_filter.mp hk_mem with ⟨hkD_T, hkg, m, hgm, hkm⟩
  have hstep4 : IsSharpFilling α (replaceColZero T.diagram k g) m (sharpStepFourLabel T k g m) :=
    isSharpFilling_stepFour T hk_mem hk_max hkm (hTD ▸ hg_notMem)
  obtain ⟨hLf, ⟨rmf, _, _, hLf_rmf, hV_empty⟩, hfix, hperm⟩ :=
    sharpStepFiveLoop_spec n g (sharpStepFourLabel T k g m) (Nat.sub_le n g.1) hstep4
      (by simp [sharpStepFourLabel_def])
  let T_out : KohnertTableau α := kohnertTableauOfSharpFilling hLf hLf_rmf hV_empty
  have hT_out_diag : T_out.diagram = replaceColZero D k g := by
    change replaceColZero T.diagram k g = replaceColZero D k g; rw [hTD]
  have hD' : replaceColZero D k g ∈ kohnertDiagrams α :=
    hT_out_diag ▸ T_out.diagram_mem_kohnertDiagrams
  have hsharp : sharpOp α g D = some (replaceColZero D k g, k) :=
    sharpOp_eq_some_iff.mpr ⟨hD, hTD ▸ hkD_T, hkg, rfl, hD', fun r hrD hkr hrg ↦
      sharpAlgo_notMem_between_not_kohnert T hTD hg_notMem hk_max hrD hkr hrg⟩
  refine ⟨k, m, hD', hk_mem, hk_max, hgm, hkm, hsharp, ?_⟩
  intro T'
  have hT'_eq : T' = T_out := KohnertTableau.diagram_injective
    ((kohnertDiagramsEquivKohnertTableaux_apply_diagram α _).trans hT_out_diag.symm)
  rw [hT'_eq]
  refine ⟨fun r c hcond ↦ ?_, fun r v hgr hrm hlbl_v ↦ ?_⟩
  · change sharpStepFiveLoop m n g (sharpStepFourLabel T k g m) r c = T.label r c
    rcases hcond with hc | ⟨hrg, hrk⟩ | hmr
    · rw [hfix r c (Or.inl hc)]; simp [sharpStepFourLabel_def, hc.ne']
    · rw [hfix r c (Or.inr (Or.inl hrg))]
      cases c with
      | zero => simp [sharpStepFourLabel_def, hrg.ne, hrk]
      | succ _ => simp [sharpStepFourLabel_def]
    · rw [hfix r c (Or.inr (Or.inr hmr))]
      cases c with
      | zero => simp [sharpStepFourLabel_def, (lt_of_le_of_lt hgm hmr).ne',
          (lt_of_le_of_lt (hkg.trans hgm) hmr).ne']
      | succ _ => simp [sharpStepFourLabel_def]
  · obtain ⟨r₀, hgr₀, hr₀m, hstep4_v⟩ := hperm r v hgr hrm hlbl_v
    simp only [sharpStepFourLabel_def, ↓reduceIte] at hstep4_v
    rcases eq_or_ne r₀ g with hr₀g | hr₀g
    · rw [hr₀g] at hstep4_v; simp only [↓reduceIte, Option.some.injEq] at hstep4_v
      exact Or.inl hstep4_v.symm
    · have hr₀k : r₀ ≠ k := fun heq ↦ hr₀g (le_antisymm (heq ▸ hkg) hgr₀)
      simp only [hr₀g, hr₀k, ↓reduceIte] at hstep4_v; exact Or.inr ⟨r₀, hgr₀, hr₀m, hstep4_v⟩

/-- Exact well-definedness criterion for `sharpOp`: for `D ∈ kohnertDiagrams α`,
`(sharpOp α g D).isSome` holds if and only if column `0` of `D` has strictly fewer cells strictly
above row `g` than there are indices `r ≥ g` with `0 < α r`. -/
theorem isSome_sharpOp_iff {α : Fin n → ℕ} {g : Fin n} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) :
    (sharpOp α g D).isSome ↔
      ((diagramColSet D 0).filter (g < ·)).card <
        (Finset.univ.filter fun r : Fin n ↦ g ≤ r ∧ 0 < α r).card := by
  refine ⟨sharpOp_isSome_imp_card_lt, fun hcard ↦ ?_⟩
  by_cases hg : g ∈ diagramColSet D 0
  · rw [sharpOp_of_mem_colZero hD hg]; rfl
  · obtain ⟨k, _, _, _, _, _, _, hsharp, _⟩ := sharpAlgo_exists_of_notMem hD hcard hg
    rw [hsharp]; rfl

/-- Labels fixed and interval-permuted by `sharpOp`: if `sharpOp α g D = some (D', k)` and `(k, 0)`
carries label `m` in `T = Label_α(D)`, then `m ≥ g`, `T' = Label_α(D')` agrees with `T` at every
cell `(r, c)` with `0 < c`, or `(r < g ∧ r ≠ k)`, or `m < r`, and every label appearing in
column `0` of `T'` at a row in `[g, m]` is either `m` or already appeared in column `0` of `T` at
a row in `[g, m]`. -/
theorem sharpOp_label_properties {α : Fin n → ℕ} {g : Fin n} {D D' : Diagram n} {k m : Fin n}
    (hD : D ∈ kohnertDiagrams α) (hsharp : sharpOp α g D = some (D', k))
    (hkm : (kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩).label k 0 = some m) :
    ∃ hD' : D' ∈ kohnertDiagrams α,
      g ≤ m ∧
      (∀ r ∈ diagramColSet D 0, k < r → r ≤ g →
        ∀ s : Fin n, (kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩).label r 0 = some s → s < g) ∧
      (let T := kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩
       let T' := kohnertDiagramsEquivKohnertTableaux α ⟨D', hD'⟩
       (∀ (r : Fin n) (c : ℕ), (0 < c ∨ (r < g ∧ r ≠ k) ∨ m < r) → T'.label r c = T.label r c) ∧
       (∀ (r v : Fin n), g ≤ r → r ≤ m → T'.label r 0 = some v →
         v = m ∨ ∃ r₀ : Fin n, g ≤ r₀ ∧ r₀ ≤ m ∧ T.label r₀ 0 = some v)) := by
  have hcard := sharpOp_isSome_imp_card_lt (by rw [hsharp]; rfl)
  by_cases hg : g ∈ diagramColSet D 0
  · rw [sharpOp_of_mem_colZero hD hg, Option.some.injEq, Prod.mk.injEq] at hsharp
    rcases hsharp with ⟨hD'_eq, hk_eq⟩; subst hD'_eq; subst hk_eq
    set T := kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩
    exact ⟨hD, T.entry_ge_row hkm,
      fun _ _ hgt hle _ _ ↦ absurd (lt_of_lt_of_le hgt hle) (lt_irrefl g),
      fun _ _ _ ↦ rfl, fun r _ hgr hrm hv ↦ Or.inr ⟨r, hgr, hrm, hv⟩⟩
  · obtain ⟨k₀, m₀, hD'₀, _, hk₀_max, hgm₀, hkm₀, hsharp₀, hprops⟩ :=
      sharpAlgo_exists_of_notMem hD hcard hg
    rw [hsharp₀, Option.some.injEq, Prod.mk.injEq] at hsharp
    rcases hsharp with ⟨hD'_eq, hk_eq⟩; subst hk_eq; subst hD'_eq
    have hm_eq : m₀ = m := Option.some.inj (hkm₀.symm.trans hkm); subst hm_eq
    set T := kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩
    have hTD : T.diagram = D := kohnertDiagramsEquivKohnertTableaux_apply_diagram α ⟨D, hD⟩
    refine ⟨hD'₀, hgm₀, fun r hrD hkr hrg s hrs ↦ ?_, hprops⟩
    by_contra hge_g
    exact not_le_of_gt hkr
      (hk₀_max r (Finset.mem_filter.mpr ⟨hTD.symm ▸ hrD, hrg, s, le_of_not_gt hge_g, hrs⟩))

/-- `Label_α(D')` and `Label_α(D)` agree outside column-`0` cells in `{k} ∪ [g, m]` whenever
`sharpOp α g D = some (D', k)` and `(k, 0)` carries label `m` in `Label_α(D)`. -/
theorem sharpOp_label_eq {α : Fin n → ℕ} {g : Fin n} {D D' : Diagram n} {k m : Fin n}
    (hD : D ∈ kohnertDiagrams α) (hD' : D' ∈ kohnertDiagrams α)
    (hsharp : sharpOp α g D = some (D', k))
    (hkm : (kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩).label k 0 = some m)
    {r : Fin n} {c : ℕ} (hcond : 0 < c ∨ (r < g ∧ r ≠ k) ∨ m < r) :
    (kohnertDiagramsEquivKohnertTableaux α ⟨D', hD'⟩).label r c =
      (kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩).label r c :=
  (sharpOp_label_properties hD hsharp hkm).choose_spec.2.2.1 r c hcond

end SharpAlgorithm

/-! ### Commutativity of $\sharp_g$ Operators -/

section SharpCommute

variable {n : ℕ}

private lemma mem_colZero_replace_of_ne {D : Diagram n} {old new r : Fin n}
    (hr : r ∈ diagramColSet D 0) (hne : r ≠ old) :
    r ∈ diagramColSet (replaceColZero D old new) 0 := by simp [hne, hr]

private lemma mem_colZero_of_replace_of_ne {D : Diagram n} {old new r : Fin n}
    (hr : r ∈ diagramColSet (replaceColZero D old new) 0) (hne : r ≠ new) :
    r ≠ old ∧ r ∈ diagramColSet D 0 := by simpa [hne] using hr

/-- Extract the label of a column-`0` cell in a Kohnert diagram `D ∈ kohnertDiagrams α`. -/
theorem label_of_colZero {α : Fin n → ℕ} {D : Diagram n} (hD : D ∈ kohnertDiagrams α)
    {k : Fin n} (hkD : k ∈ diagramColSet D 0) :
    ∃ m : Fin n, (kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩).label k 0 = some m :=
  Option.isSome_iff_exists.mp
    (((kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩).isSome_label_iff k 0).mpr
      ((kohnertDiagramsEquivKohnertTableaux_apply_diagram α ⟨D, hD⟩) ▸
        mem_diagramColSet_iff.mp hkD))

private lemma sharpOp_eq_from_stepTwo {α : Fin n → ℕ} {g : Fin n} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) (hg_notMem : g ∉ diagramColSet D 0) {k m : Fin n}
    (hkD : k ∈ diagramColSet D 0) (hkg : k ≤ g) (hgm : g ≤ m)
    (hkm : (kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩).label k 0 = some m)
    (hbetween : ∀ r ∈ diagramColSet D 0, k < r → r ≤ g →
      ∀ s : Fin n, (kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩).label r 0 = some s → s < g) :
    sharpOp α g D = some (replaceColZero D k g, k) := by
  set T := kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩
  have hTD : T.diagram = D := kohnertDiagramsEquivKohnertTableaux_apply_diagram α ⟨D, hD⟩
  have hk_step2 : k ∈ sharpStepTwoRows T g := Finset.mem_filter.mpr ⟨hTD ▸ hkD, hkg, m, hgm, hkm⟩
  let U := Finset.univ.filter fun i : Fin n ↦ g ≤ i ∧ 0 < α i
  have hsub : (diagramColSet D 0).filter (g < ·) ⊆ U.image (fun i ↦ T.placement i 0) := by
    intro r hr; rcases Finset.mem_filter.mp hr with ⟨hrD, hgr⟩
    rcases T.isKohnertPlacement_placement.2.1 (r, 0) (hTD ▸ mem_diagramColSet_iff.mp hrD) with
      ⟨i, hi0, hpli⟩
    dsimp only at hi0 hpli
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, hgr.le.trans (hpli ▸ T.entry_ge_row (T.label_placement_of_lt hi0)), hi0⟩,
      hpli⟩
  have hcard : ((diagramColSet D 0).filter (g < ·)).card < U.card :=
    lt_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr
      ⟨k, Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr
          ⟨Finset.mem_univ m, hgm, T.lt_apply_of_label_eq_some hkm⟩,
          (T.placement_eq_iff (T.lt_apply_of_label_eq_some hkm)).mpr hkm⟩,
        by simp [not_lt_of_ge hkg]⟩)) Finset.card_image_le
  obtain ⟨k₀, _, _, hk₀_mem, hk₀_max, _, _, hsharp₀, _⟩ :=
    sharpAlgo_exists_of_notMem hD hcard hg_notMem
  have hk_eq : k₀ = k := le_antisymm (by
    by_contra hlt; rcases Finset.mem_filter.mp hk₀_mem with ⟨hk₀D, hk₀g, s, hgs, hk₀s⟩
    exact not_lt_of_ge hgs (hbetween k₀ (hTD ▸ hk₀D) (lt_of_not_ge hlt) hk₀g s hk₀s))
    (hk₀_max k hk_step2)
  rwa [hk_eq] at hsharp₀

private lemma sharpComm_placement_m1_lt_g2 {α : Fin n → ℕ} {g₁ g₂ k₁ k₂ m₁ : Fin n}
    {D D₁ : Diagram n} (hg : g₁ < g₂) (hk : k₂ < k₁) (hk₁_lt_g₁ : k₁ < g₁)
    (hD₁_eq : D₁ = replaceColZero D k₁ g₁)
    (T T₁ : KohnertTableau α) (hTD : T.diagram = D) (hT₁D₁ : T₁.diagram = D₁)
    (hkm₁ : T.label k₁ 0 = some m₁)
    (hfix₁ : ∀ (r : Fin n) (c : ℕ),
      (0 < c ∨ (r < g₁ ∧ r ≠ k₁) ∨ m₁ < r) → T₁.label r c = T.label r c)
    (hbet₂ : ∀ r ∈ diagramColSet D₁ 0, k₂ < r → r ≤ g₂ →
      ∀ s : Fin n, T₁.label r 0 = some s → s < g₂) :
    m₁ < g₂ := by
  have hk₂g₁_lt : k₂ < g₁ := lt_trans hk hk₁_lt_g₁
  have hm₁_pos : 0 < α m₁ := T.lt_apply_of_label_eq_some hkm₁
  have hk₁_not_D₁ : k₁ ∉ diagramColSet D₁ 0 := by simp [hD₁_eq, hk₁_lt_g₁.ne]
  have hge_g₁_of_pl : ∀ {u : Fin n} (hu0 : 0 < α u),
      (T.placement u 0 < g₁ → T.placement u 0 = k₁) → g₁ ≤ T₁.placement u 0 := by
    intro u hu0 hT_k₁; by_contra hlt_g₁
    have hlt' : T₁.placement u 0 < g₁ := lt_of_not_ge hlt_g₁
    have hne_k₁ : T₁.placement u 0 ≠ k₁ := fun heq ↦
      hk₁_not_D₁ (heq ▸ mem_colZero_of_label hT₁D₁ (T₁.label_placement_of_lt hu0))
    have heq_lbl := (hfix₁ (T₁.placement u 0) 0 (Or.inr (Or.inl ⟨hlt', hne_k₁⟩))).symm.trans
      (T₁.label_placement_of_lt hu0)
    exact hne_k₁ (((T.placement_eq_iff hu0).mpr heq_lbl) ▸
      hT_k₁ (((T.placement_eq_iff hu0).mpr heq_lbl) ▸ hlt'))
  have hpl₁_lt_g₂ : T₁.placement m₁ 0 < g₂ := by
    by_contra hge
    let Rge : Finset (Fin n) := (diagramColSet D 0).filter (g₂ ≤ ·)
    have hRge_eq : (diagramColSet D₁ 0).filter (g₂ ≤ ·) = Rge := by
      ext r; simp only [Rge, hD₁_eq, diagramColSet_replaceColZero_zero, Finset.mem_filter,
        Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨h, hgr⟩ ↦ ⟨(h.resolve_left (not_le_of_gt hg ∘ (· ▸ hgr))).2, hgr⟩,
        fun ⟨hrD, hgr⟩ ↦ ⟨Or.inr ⟨(lt_of_lt_of_le (lt_trans hk₁_lt_g₁ hg) hgr).ne', hrD⟩, hgr⟩⟩
    let Uge : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ 0 < α u ∧ T.placement u 0 ∈ Rge
    have hm₁_not_Uge : m₁ ∉ Uge := fun hm ↦ not_le_of_gt (lt_trans hk₁_lt_g₁ hg) <|
      (T.placement_eq_iff hm₁_pos).mpr hkm₁ ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hm).2.2).2
    have hpl₁_mem_Rge : T₁.placement m₁ 0 ∈ Rge := hRge_eq ▸ Finset.mem_filter.mpr
      ⟨mem_colZero_of_label hT₁D₁ (T₁.label_placement_of_lt hm₁_pos), le_of_not_gt hge⟩
    have hnot_sub : ¬ Uge.image (fun u ↦ T₁.placement u 0) ⊆ Rge.erase (T₁.placement m₁ 0) := by
      intro hsub; have hle := Finset.card_le_card hsub
      rw [card_placement_image_eq T₁ Uge fun _ hu ↦ (Finset.mem_filter.mp hu).2.1,
        card_placement_preimage_eq T (hTD ▸ Finset.filter_subset _ _),
        Finset.card_erase_of_mem hpl₁_mem_Rge] at hle
      have hpos : 0 < Rge.card := Finset.card_pos.mpr ⟨_, hpl₁_mem_Rge⟩; omega
    rcases Finset.not_subset.mp hnot_sub with ⟨_, hru₁_img, hru₁_not⟩
    rcases Finset.mem_image.mp hru₁_img with ⟨u, hu_Uge, rfl⟩
    rcases (Finset.mem_filter.mp hu_Uge).2 with ⟨hu0, hplu_Rge⟩
    have hpl₁_ne : T₁.placement u 0 ≠ T₁.placement m₁ 0 := fun heq ↦
      hm₁_not_Uge ((T₁.isKohnertPlacement_placement.2.2.1 0 u m₁ hu0 hm₁_pos heq) ▸ hu_Uge)
    have hru₁_lt_g₂ : T₁.placement u 0 < g₂ := by
      by_contra hge_u
      exact hru₁_not (Finset.mem_erase.mpr ⟨hpl₁_ne, hRge_eq ▸ Finset.mem_filter.mpr
        ⟨mem_colZero_of_label hT₁D₁ (T₁.label_placement_of_lt hu0), le_of_not_gt hge_u⟩⟩)
    exact not_lt_of_ge ((Finset.mem_filter.mp hplu_Rge).2.trans
        (T.entry_ge_row (T.label_placement_of_lt hu0)))
      (hbet₂ _ (mem_colZero_of_label hT₁D₁ (T₁.label_placement_of_lt hu0))
        (lt_of_lt_of_le hk₂g₁_lt (hge_g₁_of_pl hu0 fun hlt ↦
          absurd (Finset.mem_filter.mp hplu_Rge).2 (not_le_of_gt (lt_trans hlt hg))))
        hru₁_lt_g₂.le u (T₁.label_placement_of_lt hu0))
  exact hbet₂ _ (mem_colZero_of_label hT₁D₁ (T₁.label_placement_of_lt hm₁_pos))
    (lt_of_lt_of_le hk₂g₁_lt (hge_g₁_of_pl hm₁_pos fun _ ↦ (T.placement_eq_iff hm₁_pos).mpr hkm₁))
    hpl₁_lt_g₂.le m₁ (T₁.label_placement_of_lt hm₁_pos)

/-- Forward conditional commutativity of `sharpOp`: if `g₁ < g₂`,
`sharpOp α g₁ D = some (D₁, k₁)`, `sharpOp α g₂ D₁ = some (Dfinal, k₂)`, and `k₂ < k₁`, then
applying `sharpOp α g₂` followed by `sharpOp α g₁` to `D` also succeeds with the same row outputs
`k₂`, `k₁` and the same final diagram `Dfinal`. -/
theorem sharpOp_comm_of_lt_gt {α : Fin n → ℕ} {g₁ g₂ k₁ k₂ : Fin n} {D D₁ Dfinal : Diagram n}
    (hg : g₁ < g₂) (h₁ : sharpOp α g₁ D = some (D₁, k₁))
    (h₂ : sharpOp α g₂ D₁ = some (Dfinal, k₂)) (hk : k₂ < k₁) :
    ∃ D₂ ∈ kohnertDiagrams α,
      sharpOp α g₂ D = some (D₂, k₂) ∧ sharpOp α g₁ D₂ = some (Dfinal, k₁) := by
  rcases sharpOp_eq_some_iff.mp h₁ with ⟨hD, hk₁D, hk₁g₁, hD₁_eq, hD₁, _⟩
  rcases sharpOp_eq_some_iff.mp h₂ with ⟨_, hk₂D₁, hk₂g₂, hDf_eq, hDf, _⟩
  have hk₂g₁_lt : k₂ < g₁ := lt_of_lt_of_le hk hk₁g₁
  have hg₂_not_D₁ : g₂ ∉ diagramColSet D₁ 0 := fun hg₂D₁ ↦ by
    rw [sharpOp_of_mem_colZero hD₁ hg₂D₁, Option.some.injEq, Prod.mk.injEq] at h₂
    exact (lt_trans hk₂g₁_lt hg).ne h₂.2.symm
  have hg₂_not_D : g₂ ∉ diagramColSet D 0 := fun hg₂D ↦ hg₂_not_D₁ <|
    hD₁_eq ▸ mem_colZero_replace_of_ne hg₂D (lt_of_le_of_lt hk₁g₁ hg).ne'
  by_cases hg₁D : g₁ ∈ diagramColSet D 0
  · rw [sharpOp_of_mem_colZero hD hg₁D, Option.some.injEq, Prod.mk.injEq] at h₁
    rcases h₁ with ⟨rfl, rfl⟩
    exact ⟨Dfinal, hDf, h₂, sharpOp_of_mem_colZero hDf
      (hDf_eq ▸ mem_colZero_replace_of_ne hg₁D hk.ne')⟩
  · have hk₁_lt_g₁ : k₁ < g₁ := lt_of_le_of_ne hk₁g₁ (fun heq ↦ hg₁D (heq ▸ hk₁D))
    set T := kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩
    set T₁ := kohnertDiagramsEquivKohnertTableaux α ⟨D₁, hD₁⟩
    have hTD : T.diagram = D := kohnertDiagramsEquivKohnertTableaux_apply_diagram α ⟨D, hD⟩
    have hT₁D₁ : T₁.diagram = D₁ := kohnertDiagramsEquivKohnertTableaux_apply_diagram α ⟨D₁, hD₁⟩
    obtain ⟨m₁, hkm₁⟩ := label_of_colZero hD hk₁D
    obtain ⟨m₂, hkm₂_T₁⟩ := label_of_colZero hD₁ hk₂D₁
    obtain ⟨_, hg₁m₁, hbet₁, hfix₁, _⟩ := sharpOp_label_properties hD h₁ hkm₁
    obtain ⟨_, hg₂m₂, hbet₂, _, _⟩ := sharpOp_label_properties hD₁ h₂ hkm₂_T₁
    have hm₁_lt_g₂ :=
      sharpComm_placement_m1_lt_g2 hg hk hk₁_lt_g₁ hD₁_eq T T₁ hTD hT₁D₁ hkm₁ hfix₁ hbet₂
    have hk₂D := (mem_colZero_of_replace_of_ne (hD₁_eq ▸ hk₂D₁) hk₂g₁_lt.ne).2
    have hkm₂_T : T.label k₂ 0 = some m₂ :=
      (hfix₁ k₂ 0 (Or.inr (Or.inl ⟨hk₂g₁_lt, hk.ne⟩))).symm.trans hkm₂_T₁
    set D₂ := replaceColZero D k₂ g₂
    have hsharp_D_g₂ : sharpOp α g₂ D = some (D₂, k₂) :=
      sharpOp_eq_from_stepTwo hD hg₂_not_D hk₂D hk₂g₂ hg₂m₂ hkm₂_T fun r hrD hk₂r hrg₂ s hrs ↦ by
        rcases eq_or_ne r k₁ with rfl | hrk₁
        · exact (Option.some.inj (hrs.symm.trans hkm₁)) ▸ hm₁_lt_g₂
        · have hrD₁ := hD₁_eq ▸ mem_colZero_replace_of_ne hrD hrk₁
          by_cases hlt_g₁ : r < g₁
          · exact hbet₂ r hrD₁ hk₂r hrg₂ s ((hfix₁ r 0 (Or.inr (Or.inl ⟨hlt_g₁, hrk₁⟩))).trans hrs)
          · by_cases hgt_m₁ : m₁ < r
            · exact hbet₂ r hrD₁ hk₂r hrg₂ s ((hfix₁ r 0 (Or.inr (Or.inr hgt_m₁))).trans hrs)
            · have hs0 : 0 < α s := T.lt_apply_of_label_eq_some hrs
              let r₁ := T₁.placement s 0
              have hr₁_lbl : T₁.label r₁ 0 = some s := T₁.label_placement_of_lt hs0
              have hr₁_D₁ := mem_colZero_of_label hT₁D₁ hr₁_lbl
              have hr₁_ge_g₁ : g₁ ≤ r₁ := by_contra fun hlt' ↦ hlt_g₁ <| T.row_unique hrs
                ((hfix₁ r₁ 0 (Or.inr (Or.inl ⟨lt_of_not_ge hlt', fun heq ↦ by
                  simp [heq, hD₁_eq, hk₁_lt_g₁.ne] at hr₁_D₁⟩))).symm.trans hr₁_lbl) ▸
                lt_of_not_ge hlt'
              have hr₁_le_m₁ : r₁ ≤ m₁ := by_contra fun hgt' ↦ hgt_m₁ <| T.row_unique hrs
                ((hfix₁ r₁ 0 (Or.inr (Or.inr (lt_of_not_ge hgt')))).symm.trans hr₁_lbl) ▸
                lt_of_not_ge hgt'
              exact hbet₂ r₁ hr₁_D₁ (lt_of_lt_of_le hk₂g₁_lt hr₁_ge_g₁)
                (hr₁_le_m₁.trans hm₁_lt_g₂.le) s hr₁_lbl
    obtain ⟨hD₂, _, _, hfix₂, _⟩ := sharpOp_label_properties hD hsharp_D_g₂ hkm₂_T
    have hsharp_D₂_g₁ : sharpOp α g₁ D₂ = some (replaceColZero D₂ k₁ g₁, k₁) :=
      sharpOp_eq_from_stepTwo hD₂ (by simp [D₂, hg.ne, hg₁D]) (by simp [D₂, hk.ne', hk₁D])
        hk₁g₁ hg₁m₁
        ((hfix₂ k₁ 0 (Or.inr (Or.inl ⟨lt_of_le_of_lt hk₁g₁ hg, hk.ne'⟩))).trans hkm₁)
        fun r hrD₂ hk₁r hrg₁ s hrs ↦ hbet₁ r
          (mem_colZero_of_replace_of_ne hrD₂ (not_le_of_gt hg ∘ (· ▸ hrg₁))).2 hk₁r hrg₁ s
          ((hfix₂ r 0 (Or.inr (Or.inl ⟨lt_of_le_of_lt hrg₁ hg, (lt_trans hk hk₁r).ne'⟩))).symm.trans
            hrs)
    have hcomm_diag : replaceColZero D₂ k₁ g₁ = Dfinal := by
      rw [hDf_eq, hD₁_eq]; exact replaceColZero_comm hk₂g₁_lt.ne (lt_trans hk₁_lt_g₁ hg).ne'
    exact ⟨D₂, hD₂, hsharp_D_g₂, hcomm_diag ▸ hsharp_D₂_g₁⟩

/-- Reverse conditional commutativity of `sharpOp`: if `g₁ < g₂`,
`sharpOp α g₂ D = some (D₂, k₂)`, `sharpOp α g₁ D₂ = some (Dfinal, k₁)`, and `k₂ < k₁`, then
applying `sharpOp α g₁` followed by `sharpOp α g₂` to `D` also succeeds with the same row outputs
`k₁`, `k₂` and the same final diagram `Dfinal`. -/
theorem sharpOp_comm_rev_of_lt_gt {α : Fin n → ℕ} {g₁ g₂ k₁ k₂ : Fin n} {D D₂ Dfinal : Diagram n}
    (hg : g₁ < g₂) (h₂ : sharpOp α g₂ D = some (D₂, k₂))
    (h₁ : sharpOp α g₁ D₂ = some (Dfinal, k₁)) (hk : k₂ < k₁) :
    ∃ D₁ ∈ kohnertDiagrams α,
      sharpOp α g₁ D = some (D₁, k₁) ∧ sharpOp α g₂ D₁ = some (Dfinal, k₂) := by
  rcases sharpOp_eq_some_iff.mp h₂ with ⟨hD, hk₂D, hk₂g₂, hD₂_eq, hD₂, _⟩
  rcases sharpOp_eq_some_iff.mp h₁ with ⟨_, hk₁D₂, hk₁g₁, hDf_eq, hDf, _⟩
  have hk₂g₁_lt : k₂ < g₁ := lt_of_lt_of_le hk hk₁g₁
  have hg₂_not_D : g₂ ∉ diagramColSet D 0 := fun hg₂D ↦ by
    rw [sharpOp_of_mem_colZero hD hg₂D, Option.some.injEq, Prod.mk.injEq] at h₂
    exact (lt_trans hk₂g₁_lt hg).ne h₂.2.symm
  have hk₁D := (mem_colZero_of_replace_of_ne (hD₂_eq ▸ hk₁D₂) (lt_of_le_of_lt hk₁g₁ hg).ne).2
  by_cases hg₁D : g₁ ∈ diagramColSet D 0
  · rw [sharpOp_of_mem_colZero hD₂ (hD₂_eq ▸ mem_colZero_replace_of_ne hg₁D hk₂g₁_lt.ne'),
      Option.some.injEq, Prod.mk.injEq] at h₁
    rcases h₁ with ⟨rfl, rfl⟩
    exact ⟨D, hD, sharpOp_of_mem_colZero hD hg₁D, h₂⟩
  · set T := kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩
    have hTD : T.diagram = D := kohnertDiagramsEquivKohnertTableaux_apply_diagram α ⟨D, hD⟩
    obtain ⟨m₂, hkm₂⟩ := label_of_colZero hD hk₂D
    obtain ⟨m₁, hkm₁_T₂⟩ := label_of_colZero hD₂ hk₁D₂
    obtain ⟨_, hg₂m₂, hbet₂, hfix₂, _⟩ := sharpOp_label_properties hD h₂ hkm₂
    obtain ⟨_, hg₁m₁, hbet₁, _, _⟩ := sharpOp_label_properties hD₂ h₁ hkm₁_T₂
    have hkm₁_T : T.label k₁ 0 = some m₁ :=
      (hfix₂ k₁ 0 (Or.inr (Or.inl ⟨lt_of_le_of_lt hk₁g₁ hg, hk.ne'⟩))).symm.trans hkm₁_T₂
    set D₁ := replaceColZero D k₁ g₁
    have hsharp_D_g₁ : sharpOp α g₁ D = some (D₁, k₁) :=
      sharpOp_eq_from_stepTwo hD hg₁D hk₁D hk₁g₁ hg₁m₁ hkm₁_T fun r hrD hk₁r hrg₁ s hrs ↦
        hbet₁ r (hD₂_eq ▸ mem_colZero_replace_of_ne hrD (lt_trans hk hk₁r).ne') hk₁r hrg₁ s
          ((hfix₂ r 0 (Or.inr (Or.inl ⟨lt_of_le_of_lt hrg₁ hg, (lt_trans hk hk₁r).ne'⟩))).trans hrs)
    obtain ⟨hD₁, _, _, hfix₁, hperm₁⟩ := sharpOp_label_properties hD hsharp_D_g₁ hkm₁_T
    have hm₁_lt_g₂ : m₁ < g₂ := hbet₂ k₁ hk₁D hk (hk₁g₁.trans hg.le) m₁ hkm₁_T
    have hsharp_D₁_g₂ : sharpOp α g₂ D₁ = some (replaceColZero D₁ k₂ g₂, k₂) :=
      sharpOp_eq_from_stepTwo hD₁ (by simp [D₁, hg.ne', hg₂_not_D]) (by simp [D₁, hk.ne, hk₂D])
        hk₂g₂ hg₂m₂ ((hfix₁ k₂ 0 (Or.inr (Or.inl ⟨hk₂g₁_lt, hk.ne⟩))).trans hkm₂)
        fun r hrD₁ hk₂r hrg₂ s hrs ↦ by
          by_cases hlt_g₁ : r < g₁
          · rcases mem_colZero_of_replace_of_ne hrD₁ hlt_g₁.ne with ⟨hrk₁, hrD⟩
            exact hbet₂ r hrD hk₂r hrg₂ s
              ((hfix₁ r 0 (Or.inr (Or.inl ⟨hlt_g₁, hrk₁⟩))).symm.trans hrs)
          · by_cases hgt_m₁ : m₁ < r
            · exact hbet₂ r (mem_colZero_of_replace_of_ne hrD₁
                (lt_of_le_of_lt hg₁m₁ hgt_m₁).ne').2 hk₂r hrg₂ s
                ((hfix₁ r 0 (Or.inr (Or.inr hgt_m₁))).symm.trans hrs)
            · rcases hperm₁ r s (le_of_not_gt hlt_g₁) (le_of_not_gt hgt_m₁) hrs with
                rfl | ⟨r₀, hg₁r₀, hr₀m₁, hrs₀⟩
              · exact hm₁_lt_g₂
              · exact hbet₂ r₀ (mem_colZero_of_label hTD hrs₀) (lt_of_lt_of_le hk₂g₁_lt hg₁r₀)
                  (hr₀m₁.trans hm₁_lt_g₂.le) s hrs₀
    have hcomm_diag : replaceColZero D₁ k₂ g₂ = Dfinal := by
      rw [hDf_eq, hD₂_eq]; exact replaceColZero_comm (lt_of_le_of_lt hk₁g₁ hg).ne hk₂g₁_lt.ne'
    exact ⟨D₁, hD₁, hsharp_D_g₁, hcomm_diag ▸ hsharp_D₁_g₂⟩

end SharpCommute

end Papers.arxiv_2206_08993
