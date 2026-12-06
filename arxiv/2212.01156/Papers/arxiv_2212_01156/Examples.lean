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
public import Papers.arxiv_2212_01156.OptBWT
public import Papers.arxiv_2212_01156.SAPConstruction

/-!
# Worked DNA Examples and Non-Vacuity Witnesses

This module verifies every concrete worked example from Cenzato, Guerrini, Lipták, and Rosone
(`arXiv:2212.01156`) over the four-letter DNA alphabet `A < C < G < T`, serving simultaneously as
exact paper-fidelity checks and unconditional non-degenerate ground witnesses:

- **Section 2 (`main.tex:314`)**: `CAAACCCTTTTG` has Parikh vector `(A:3, C:4, G:1, T:4)` and `5`
  equal-letter runs.
- **Figure 1 (`main.tex:256-305`, `main.tex:233`)**: `M = {TCGA, GGAA, TCCT, TTCT, GCCT}` of total
  length `25`, verifying the exact `mdolBWT` (`17` runs), `concatBWT`/`noConcatBWT` dollar-collapse
  agreement, `sapArray`, `dolEBWT` (`17` runs), `colexBWT` (`14` runs), `optBWT` (`11` runs,
  matching Figure 1 character-for-character), an explicit realizing permutation `[TTCT, GCCT, TCCT,
  GGAA, TCGA]`, and strict suboptimality of the lexicographic and colexicographic heuristics
  (`11 < 14 < 17`).
- **Table 1 (`main.tex:361-383, 405-406`)**: `M = {TGA, CACAA, AGAGT, TAA, CGAGT, CCA, TA}` of
  total length `33`, verifying the exact `mdolBWT` (`23` runs), `sapArray`, `reducedSapArray`,
  `optBWTFromReducedSap = optBWT` (`16` runs, with `AACGT` in the second interesting interval as
  noted at `main.tex:406`), and explicit realizing permutations for both `AACGT` and Table 1's
  displayed `AAGCT` optimal BWT (`16` runs).
- **SAIS & BCR witnesses (`Sections 3.2–3.3`)**: concrete instantiations of `sais_sap_propagation`
  and `bcr_complete` on Figure 1.
-/

public section

namespace Papers.arxiv_2212_01156

section KernelSortHelper

private def insertSorted {β : Type*} (le : β → β → Bool) (x : β) : List β → List β
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertSorted le x ys

private def insertionSort {β : Type*} (le : β → β → Bool) : List β → List β
  | [] => []
  | x :: xs => insertSorted le x (insertionSort le xs)

private theorem insertSorted_perm {β : Type*} (le : β → β → Bool) (x : β) (l : List β) :
    (insertSorted le x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertSorted
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private theorem insertionSort_perm {β : Type*} (le : β → β → Bool) (l : List β) :
    (insertionSort le l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (insertSorted_perm le x _).trans (ih.cons x)

private theorem insertSorted_pairwise {β : Type*} {le : β → β → Bool} {R : β → β → Prop}
    (hle : ∀ a b, le a b = true ↔ R a b)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (htot : ∀ a b, R a b ∨ R b a)
    (x : β) {l : List β} (hl : l.Pairwise R) :
    (insertSorted le x l).Pairwise R := by
  induction l with
  | nil => exact List.pairwise_singleton R x
  | cons y ys ih =>
    rcases List.pairwise_cons.mp hl with ⟨hy, hys⟩
    unfold insertSorted
    split_ifs with hxy
    · have hRxy : R x y := (hle x y).mp hxy
      refine List.pairwise_cons.mpr ⟨?_, hl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hRxy
      · exact htrans x y z hRxy (hy z hmem)
    · have hRyx : R y x := (htot x y).resolve_left (fun h ↦ hxy ((hle x y).mpr h))
      refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
      intro z hz
      have hmem : z ∈ x :: ys := (insertSorted_perm le x ys).subset hz
      rcases List.mem_cons.mp hmem with rfl | hzy
      · exact hRyx
      · exact hy z hzy

private theorem insertionSort_pairwise {β : Type*} {le : β → β → Bool} {R : β → β → Prop}
    (hle : ∀ a b, le a b = true ↔ R a b)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (htot : ∀ a b, R a b ∨ R b a)
    (l : List β) :
    (insertionSort le l).Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insertSorted_pairwise hle htrans htot x ih

private theorem sortedSuffixList_eq_insertionSort {α : Type*} [LinearOrder α] {k : ℕ}
    (M : Fin k → List α) :
    sortedSuffixList M =
      insertionSort (fun p q ↦ listLexLe (termSuffix M p) (termSuffix M q)) (allSuffixPos M) := by
  symm
  apply eq_sortedSuffixList_of_perm_pairwise M (insertionSort_perm _ _)
  have hle : (insertionSort (fun p q ↦ listLexLe (termSuffix M p) (termSuffix M q))
      (allSuffixPos M)).Pairwise (fun p q ↦ termSuffix M p ≤ termSuffix M q) :=
    insertionSort_pairwise
      (le := fun p q ↦ listLexLe (termSuffix M p) (termSuffix M q))
      (R := fun p q ↦ termSuffix M p ≤ termSuffix M q)
      (fun a b ↦ listLexLe_eq_true_iff _ _)
      (fun _ _ _ h1 h2 ↦ le_trans h1 h2)
      (fun a b ↦ le_total _ _) _
  have hnd : (insertionSort (fun p q ↦ listLexLe (termSuffix M p) (termSuffix M q))
      (allSuffixPos M)).Nodup :=
    (insertionSort_perm _ _).nodup_iff.mpr (allSuffixPos_nodup M)
  exact (hle.and hnd).imp fun ⟨hle', hne'⟩ ↦
    lt_of_le_of_ne hle' (fun heq ↦ hne' (termSuffix_injective M heq))

private theorem permOfOrderList_eq_of_eq {k : ℕ} {l₁ l₂ : List (Fin k)}
    (h1 : l₁.Perm (List.finRange k)) (h2 : l₂.Perm (List.finRange k)) (heq : l₁ = l₂) :
    permOfOrderList l₁ h1 = permOfOrderList l₂ h2 := by
  subst heq
  rfl

private theorem eq_of_mergeSort_key {k : ℕ} {κ : Type*} [LinearOrder κ]
    (key : Fin k → κ) (leBool : Fin k → Fin k → Bool)
    (hle : ∀ i j, leBool i j = true ↔ key i ≤ key j)
    (hinj : Function.Injective key)
    (l : List (Fin k)) (hperm : l.Perm (List.finRange k))
    (hsort : l.Pairwise (fun i j ↦ key i ≤ key j)) :
    (List.finRange k).mergeSort leBool = l := by
  have hm_perm : ((List.finRange k).mergeSort leBool).Perm l :=
    (List.mergeSort_perm _ _).trans hperm.symm
  have hm_sort : ((List.finRange k).mergeSort leBool).Pairwise (fun i j ↦ key i ≤ key j) := by
    have hp := List.pairwise_mergeSort (l := List.finRange k) (le := leBool)
      (fun a b c hab hbc ↦ (hle a c).mpr (le_trans ((hle a b).mp hab) ((hle b c).mp hbc)))
      (fun a b ↦ by
        rw [Bool.or_eq_true, hle, hle]
        exact le_total _ _)
    exact hp.imp fun h ↦ (hle _ _).mp h
  exact hm_perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ hinj (le_antisymm h1 h2)) hm_sort hsort

private theorem finset_sort_eq {β : Type*} [LinearOrder β] (s : Finset β) (l : List β)
    (hsort : l.Pairwise (· ≤ ·)) (hnd : l.Nodup) (hmem : ∀ x, x ∈ l ↔ x ∈ s) :
    s.sort (· ≤ ·) = l := by
  have hperm : (s.sort (· ≤ ·)).Perm l := by
    rw [List.perm_ext_iff_of_nodup (s.sort_nodup _) hnd]
    intro x
    rw [Finset.mem_sort, hmem]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (s.pairwise_sort (· ≤ ·)) hsort

end KernelSortHelper

section DNAAlphabet

/-- The four-letter DNA alphabet ordered alphabetically `A < C < G < T`. -/
inductive DNA : Type
  | A | C | G | T
  deriving DecidableEq, Repr

/-- Numeric rank of a `DNA` base (`A = 0, C = 1, G = 2, T = 3`). -/
@[expose] def DNA.toNat : DNA → ℕ
  | .A => 0
  | .C => 1
  | .G => 2
  | .T => 3

/-- `DNA.toNat` is injective. -/
theorem DNA.toNat_injective : Function.Injective DNA.toNat := by
  intro a b h
  cases a <;> cases b <;> simp [DNA.toNat] at h <;> rfl

/-- Computable linear order `A < C < G < T` on `DNA`. -/
instance : LinearOrder DNA where
  le a b := a.toNat ≤ b.toNat
  lt a b := a.toNat < b.toNat
  le_refl a := le_refl a.toNat
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := DNA.toNat_injective (le_antisymm h1 h2)
  le_total a b := le_total a.toNat b.toNat
  toDecidableLE a b := inferInstanceAs (Decidable (a.toNat ≤ b.toNat))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (a.toNat < b.toNat))

private def allWithBotDNA : List (WithBot DNA) :=
  [⊥, ↑DNA.A, ↑DNA.C, ↑DNA.G, ↑DNA.T]

private theorem mem_allWithBotDNA (x : WithBot DNA) : x ∈ allWithBotDNA := by
  cases x with
  | bot => simp [allWithBotDNA]
  | coe d => cases d <;> simp [allWithBotDNA]

private theorem flushStackBWT_singleton_dna {P : WithBot DNA →₀ ℕ} {c : WithBot DNA}
    (mid : List (WithBot DNA))
    (hsort : mid.Pairwise (· ≤ ·)) (hnd : mid.Nodup)
    (hmem : ∀ x ∈ allWithBotDNA, x ∈ mid ↔ x ∈ P.support.erase c) :
    flushStackBWT [P] c = expandParikh P (mid ++ [c]) :=
  flushStackBWT_singleton_eq P c mid
    (finset_sort_eq _ mid hsort hnd fun x ↦ hmem x (mem_allWithBotDNA x))

private theorem flushStackBWT_cons_cons_dna {P Q : WithBot DNA →₀ ℕ}
    {rest : List (WithBot DNA →₀ ℕ)} {c : WithBot DNA}
    (prev : WithBot DNA) (mid : List (WithBot DNA))
    (hcand : (Q.support ∩ P.support).erase c = {prev})
    (hsort : mid.Pairwise (· ≤ ·)) (hnd : mid.Nodup)
    (hmem : ∀ x ∈ allWithBotDNA, x ∈ mid ↔ x ∈ (P.support.erase prev).erase c) :
    flushStackBWT (P :: Q :: rest) c =
      flushStackBWT (Q :: rest) prev ++ expandParikh P (prev :: (mid ++ [c])) :=
  flushStackBWT_cons_cons_eq P Q rest c prev mid hcand
    (finset_sort_eq _ mid hsort hnd fun x ↦ hmem x (mem_allWithBotDNA x))

end DNAAlphabet

section Section2Example

/-- The Section 2 example string `CAAACCCTTTTG` (`main.tex:314`). -/
@[expose] def sec2String : List DNA :=
  [.C, .A, .A, .A, .C, .C, .C, .T, .T, .T, .T, .G]

/-- `CAAACCCTTTTG` has Parikh vector `(3, 4, 1, 4)` over `(A, C, G, T)` (`main.tex:314`). -/
theorem sec2String_parikhVec :
    parikhVec sec2String .A = 3 ∧
      parikhVec sec2String .C = 4 ∧
      parikhVec sec2String .G = 1 ∧
      parikhVec sec2String .T = 4 := by
  decide

/-- `CAAACCCTTTTG` has `5` equal-letter runs (`main.tex:314`). -/
theorem sec2String_numRuns : numRuns sec2String = 5 := by
  decide

/-- Ground witness of `singleBWT_eq_rotationBWT` (`Section 2`, Footnote 2) on `TCGA`. -/
theorem singleBWT_tcga_eq_rotationBWT :
    singleBWT [DNA.T, .C, .G, .A] = rotationBWT [DNA.T, .C, .G, .A] :=
  singleBWT_eq_rotationBWT [DNA.T, .C, .G, .A]

end Section2Example

section Figure1Example

/-- The running-example collection `M = {TCGA, GGAA, TCCT, TTCT, GCCT}` (`Figure 1`,
`main.tex:301-302`). -/
@[expose] def fig1Collection : Fin 5 → List DNA
  | ⟨0, _⟩ => [.T, .C, .G, .A]
  | ⟨1, _⟩ => [.G, .G, .A, .A]
  | ⟨2, _⟩ => [.T, .C, .C, .T]
  | ⟨3, _⟩ => [.T, .T, .C, .T]
  | ⟨4, _⟩ => [.G, .C, .C, .T]

/-- Total length `‖M‖ = 25` for Figure 1. -/
theorem fig1_totalLen : totalLen fig1Collection = 25 := by
  decide

/-- Exact `inputBWT` column of Figure 1 (`main.tex:267-291`). -/
@[expose] def fig1ExpectedInputBWT : List (WithBot DNA) :=
  [↑DNA.A, ↑DNA.A, ↑DNA.T, ↑DNA.T, ↑DNA.T,
   ↑DNA.G, ↑DNA.A, ↑DNA.G, ↑DNA.T, ↑DNA.G,
   ↑DNA.T, ↑DNA.C, ↑DNA.T, ↑DNA.C, ↑DNA.C,
   ↑DNA.G, ⊥, ⊥, ↑DNA.C, ↑DNA.C,
   ↑DNA.C, ⊥, ⊥, ↑DNA.T, ⊥]

/-- `mdolBWT fig1Collection` matches Figure 1's `inputBWT` column verbatim. -/
theorem fig1_mdolBWT_eq : mdolBWT fig1Collection = fig1ExpectedInputBWT := by
  rw [mdolBWT_eq_map, sortedSuffixList_eq_insertionSort]
  rfl

/-- Figure 1's `inputBWT` has `17` equal-letter runs (`main.tex:293`). -/
theorem fig1_mdolBWT_numRuns : numRuns (mdolBWT fig1Collection) = 17 := by
  rw [fig1_mdolBWT_eq]
  rfl

/-- Collapsing distinct dollars in `concatBWT` and `noConcatBWT` both recover `mdolBWT`
(`Figure 1`, left three columns). -/
theorem fig1_concat_and_noConcat_collapse :
    (concatBWT fig1Collection).map collapseDollar = mdolBWT fig1Collection ∧
      (noConcatBWT fig1Collection).map collapseDollar = mdolBWT fig1Collection :=
  ⟨concatBWT_map_collapseDollar fig1Collection, noConcatBWT_map_collapseDollar fig1Collection⟩

/-- Exact `SAP` column of Figure 1 (`main.tex:267-291`). -/
@[expose] def fig1ExpectedSAP : List Bool :=
  [false, true, true, true, true,
   false, true, false, false, true,
   false, false, true, true, false,
   false, false, false, false, true,
   true, false, false, false, false]

/-- `sapArray fig1Collection` matches Figure 1's `SAP` column verbatim. -/
theorem fig1_sapArray_eq : sapArray fig1Collection = fig1ExpectedSAP := by
  rw [sapArray_eq_keys, sortedSuffixList_eq_insertionSort]
  rfl

/-- Exact `dolEBWT` (lexicographic ordering) column of Figure 1 (`main.tex:267-291`). -/
@[expose] def fig1ExpectedDolEBWT : List (WithBot DNA) :=
  [↑DNA.T, ↑DNA.A, ↑DNA.T, ↑DNA.A, ↑DNA.T,
   ↑DNA.A, ↑DNA.G, ↑DNA.G, ↑DNA.G, ↑DNA.T,
   ↑DNA.T, ↑DNA.C, ↑DNA.C, ↑DNA.T, ↑DNA.C,
   ↑DNA.G, ⊥, ⊥, ↑DNA.C, ↑DNA.C,
   ↑DNA.C, ⊥, ⊥, ↑DNA.T, ⊥]

private theorem fig1_lexPerm_eq :
    lexPerm fig1Collection = permOfOrderList [4, 1, 2, 0, 3] (by decide) := by
  apply permOfOrderList_eq_of_eq
  apply eq_of_mergeSort_key fig1Collection
    (fun i j ↦ listLexLe (fig1Collection i) (fig1Collection j))
    (fun i j ↦ listLexLe_eq_true_iff _ _)
    (by decide)
    [4, 1, 2, 0, 3] (by decide) (by decide)

/-- `dolEBWT fig1Collection` matches Figure 1's `dolEBWT` column verbatim. -/
theorem fig1_dolEBWT_eq : dolEBWT fig1Collection = fig1ExpectedDolEBWT := by
  rw [dolEBWT_eq_mdolBWT, mdolBWT_eq_map, fig1_lexPerm_eq, sortedSuffixList_eq_insertionSort]
  rfl

/-- Figure 1's `dolEBWT` has `17` equal-letter runs (`main.tex:293`). -/
theorem fig1_dolEBWT_numRuns : numRuns (dolEBWT fig1Collection) = 17 := by
  rw [fig1_dolEBWT_eq]
  rfl

/-- Exact `colexBWT` (reverse lexicographic ordering) column of Figure 1 (`main.tex:267-291`). -/
@[expose] def fig1ExpectedColexBWT : List (WithBot DNA) :=
  [↑DNA.A, ↑DNA.A, ↑DNA.T, ↑DNA.T, ↑DNA.T,
   ↑DNA.A, ↑DNA.G, ↑DNA.G, ↑DNA.G, ↑DNA.T,
   ↑DNA.T, ↑DNA.C, ↑DNA.C, ↑DNA.T, ↑DNA.C,
   ↑DNA.G, ⊥, ⊥, ↑DNA.C, ↑DNA.C,
   ↑DNA.C, ⊥, ⊥, ↑DNA.T, ⊥]

private theorem fig1_colexPerm_eq :
    colexPerm fig1Collection = permOfOrderList [1, 0, 4, 2, 3] (by decide) := by
  apply permOfOrderList_eq_of_eq
  apply eq_of_mergeSort_key (fun i ↦ (fig1Collection i).reverse)
    (fun i j ↦ colexLeBool (fig1Collection i) (fig1Collection j))
    (fun i j ↦ listLexLe_eq_true_iff _ _)
    (by decide)
    [1, 0, 4, 2, 3] (by decide) (by decide)

/-- `colexBWT fig1Collection` matches Figure 1's `colexBWT` column verbatim. -/
theorem fig1_colexBWT_eq : colexBWT fig1Collection = fig1ExpectedColexBWT := by
  rw [colexBWT_eq_mdolBWT, mdolBWT_eq_map, fig1_colexPerm_eq, sortedSuffixList_eq_insertionSort]
  rfl

/-- Figure 1's `colexBWT` has `14` equal-letter runs (`main.tex:293`). -/
theorem fig1_colexBWT_numRuns : numRuns (colexBWT fig1Collection) = 14 := by
  rw [fig1_colexBWT_eq]
  rfl

/-- Exact `optBWT` column of Figure 1 (`main.tex:267-291`). -/
@[expose] def fig1ExpectedOptBWT : List (WithBot DNA) :=
  [↑DNA.T, ↑DNA.T, ↑DNA.T, ↑DNA.A, ↑DNA.A,
   ↑DNA.A, ↑DNA.G, ↑DNA.G, ↑DNA.G, ↑DNA.T,
   ↑DNA.T, ↑DNA.T, ↑DNA.C, ↑DNA.C, ↑DNA.C,
   ↑DNA.G, ⊥, ⊥, ↑DNA.C, ↑DNA.C,
   ↑DNA.C, ⊥, ⊥, ↑DNA.T, ⊥]

/-- `optBWT fig1Collection` (computed by Algorithm 1) matches Figure 1's `optBWT` column
verbatim. -/
theorem fig1_optBWT_eq : optBWT fig1Collection = fig1ExpectedOptBWT := by
  rw [optBWT_eq_algoOpt, sapIntervals_eq_splitBySap, fig1_mdolBWT_eq, fig1_sapArray_eq]
  change algoOpt ([
    [↑DNA.A, ↑DNA.A, ↑DNA.T, ↑DNA.T, ↑DNA.T],
    [↑DNA.G, ↑DNA.A], [↑DNA.G], [↑DNA.T, ↑DNA.G], [↑DNA.T],
    [↑DNA.C, ↑DNA.T, ↑DNA.C], [↑DNA.C], [↑DNA.G], [⊥], [⊥],
    [↑DNA.C, ↑DNA.C, ↑DNA.C], [⊥], [⊥], [↑DNA.T], [⊥]].map parikhVec) = fig1ExpectedOptBWT
  rw [algoOpt_eq_finish_foldl]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  rw [processParikh_empty_nil _ (by decide)]
  rw [processParikh_stack_inter_singleton_nonempty [] _ [] _ (↑DNA.A) (by decide) (by decide)]
  rw [flushStackBWT_singleton_dna [↑DNA.T]] <;> try decide
  rw [processParikh_stack_inter_singleton_empty _ _ [] _ (↑DNA.G) (by decide) (by decide)]
  rw [flushStackBWT_singleton_dna []] <;> try decide
  rw [processParikh_empty_hit _ _ (↑DNA.G) (by decide) (by rfl) (by decide)]
  rw [processParikh_stack_inter_singleton_empty _ _ [] _ (↑DNA.T) (by decide) (by decide)]
  rw [flushStackBWT_singleton_dna []] <;> try decide
  rw [processParikh_empty_hit _ _ (↑DNA.T) (by decide) (by rfl) (by decide)]
  rw [processParikh_stack_inter_singleton_empty _ _ [] _ (↑DNA.C) (by decide) (by decide)]
  rw [flushStackBWT_singleton_dna []] <;> decide

/-- Figure 1's `optBWT` has `11` equal-letter runs (`main.tex:293`). -/
theorem fig1_optBWT_numRuns : numRuns (optBWT fig1Collection) = 11 := by
  rw [fig1_optBWT_eq]
  rfl

/-- Explicit permutation `[3, 4, 2, 1, 0]` (`[TTCT, GCCT, TCCT, GGAA, TCGA]`) realizing Figure 1's
`optBWT`. -/
@[expose] def fig1OptPerm : Equiv.Perm (Fin 5) :=
  permOfOrderList [3, 4, 2, 1, 0] (by decide)

/-- Reordering `fig1Collection` by `fig1OptPerm` yields `optBWT fig1Collection` verbatim. -/
theorem fig1_optBWT_realized :
    mdolBWT (fig1Collection ∘ fig1OptPerm) = optBWT fig1Collection := by
  rw [fig1_optBWT_eq, mdolBWT_eq_map, sortedSuffixList_eq_insertionSort]
  rfl

/-- **Strict suboptimality of lexicographic and colexicographic heuristics (`Section 1`,
`main.tex:233`, `Figure 1`)**: on `fig1Collection`, `optBWT` achieves `11` runs, strictly fewer
than both `colexBWT` (`14`) and `dolEBWT` (`17`), and no permutation of `fig1Collection` can
achieve fewer than `11` runs. -/
theorem fig1_heuristics_suboptimal :
    numRuns (optBWT fig1Collection) < numRuns (colexBWT fig1Collection) ∧
      numRuns (colexBWT fig1Collection) < numRuns (dolEBWT fig1Collection) ∧
      ∀ π : Equiv.Perm (Fin 5), 11 ≤ numRuns (mdolBWT (fig1Collection ∘ π)) := by
  refine ⟨by rw [fig1_optBWT_numRuns, fig1_colexBWT_numRuns]; omega,
    by rw [fig1_colexBWT_numRuns, fig1_dolEBWT_numRuns]; omega, fun π ↦ ?_⟩
  rw [← fig1_optBWT_numRuns]
  exact optBWT_optimal fig1Collection π

end Figure1Example

section Table1Example

/-- The Table 1 string collection `M = {TGA, CACAA, AGAGT, TAA, CGAGT, CCA, TA}`
(`Table 1`, `main.tex:379`). -/
@[expose] def tab1Collection : Fin 7 → List DNA
  | ⟨0, _⟩ => [.T, .G, .A]
  | ⟨1, _⟩ => [.C, .A, .C, .A, .A]
  | ⟨2, _⟩ => [.A, .G, .A, .G, .T]
  | ⟨3, _⟩ => [.T, .A, .A]
  | ⟨4, _⟩ => [.C, .G, .A, .G, .T]
  | ⟨5, _⟩ => [.C, .C, .A]
  | ⟨6, _⟩ => [.T, .A]

/-- Total length `‖M‖ = 33` for Table 1. -/
theorem tab1_totalLen : totalLen tab1Collection = 33 := by
  decide

/-- Exact `inputBWT` row of Table 1 (`main.tex:365`). -/
@[expose] def tab1ExpectedInputBWT : List (WithBot DNA) :=
  [↑DNA.A, ↑DNA.A, ↑DNA.T, ↑DNA.A, ↑DNA.T, ↑DNA.A, ↑DNA.A,
   ↑DNA.G, ↑DNA.A, ↑DNA.A, ↑DNA.C, ↑DNA.T,
   ↑DNA.C, ↑DNA.T, ↑DNA.C, ⊥, ↑DNA.G, ↑DNA.G,
   ↑DNA.C, ↑DNA.A, ⊥, ⊥, ⊥, ↑DNA.T,
   ↑DNA.A, ↑DNA.C, ↑DNA.A, ↑DNA.A, ↑DNA.G, ↑DNA.G, ⊥, ⊥, ⊥]

/-- `mdolBWT tab1Collection` matches Table 1's `inputBWT` row verbatim. -/
theorem tab1_mdolBWT_eq : mdolBWT tab1Collection = tab1ExpectedInputBWT := by
  rw [mdolBWT_eq_map, sortedSuffixList_eq_insertionSort]
  rfl

/-- Table 1's `inputBWT` has `23` equal-letter runs. -/
theorem tab1_mdolBWT_numRuns : numRuns (mdolBWT tab1Collection) = 23 := by
  rw [tab1_mdolBWT_eq]
  rfl

/-- Exact `SAP-array` row of Table 1 (`main.tex:373`). -/
@[expose] def tab1ExpectedSAP : List Bool :=
  [false, true, true, true, true, true, true,
   false, true, true, true, true,
   false, true, false, false, false, true,
   false, false, false, false, false, false,
   false, true, false, true, false, true, false, false, false]

/-- `sapArray tab1Collection` matches Table 1's `SAP-array` row verbatim. -/
theorem tab1_sapArray_eq : sapArray tab1Collection = tab1ExpectedSAP := by
  rw [sapArray_eq_keys, sortedSuffixList_eq_insertionSort]
  rfl

/-- Exact `reduced SAP-array` row of Table 1 (`main.tex:375`), setting the three monochromatic
`01` intervals (`GG`, `AA`, `GG`) to `00`. -/
@[expose] def tab1ExpectedReducedSAP : List Bool :=
  [false, true, true, true, true, true, true,
   false, true, true, true, true,
   false, true, false, false, false, false,
   false, false, false, false, false, false,
   false, true, false, false, false, false, false, false, false]

/-- `reducedSapArray tab1Collection` matches Table 1's `reduced SAP-array` row verbatim. -/
theorem tab1_reducedSapArray_eq : reducedSapArray tab1Collection = tab1ExpectedReducedSAP := by
  rw [reducedSapArray_eq_flatMap, sapIntervals_eq_splitBySap, tab1_mdolBWT_eq, tab1_sapArray_eq]
  rfl

/-- Exact `optBWT` produced by Algorithm 1 on Table 1, with `AACGT` in the second interesting
interval (`main.tex:406`). -/
@[expose] def tab1ExpectedAlgoOptBWT : List (WithBot DNA) :=
  [↑DNA.T, ↑DNA.T, ↑DNA.A, ↑DNA.A, ↑DNA.A, ↑DNA.A, ↑DNA.A,
   ↑DNA.A, ↑DNA.A, ↑DNA.C, ↑DNA.G, ↑DNA.T,
   ↑DNA.T, ↑DNA.C, ↑DNA.C, ⊥, ↑DNA.G, ↑DNA.G,
   ↑DNA.C, ↑DNA.A, ⊥, ⊥, ⊥, ↑DNA.T,
   ↑DNA.C, ↑DNA.A, ↑DNA.A, ↑DNA.A, ↑DNA.G, ↑DNA.G, ⊥, ⊥, ⊥]

/-- Exact `optBWT` row displayed in Table 1 (`main.tex:371`), with `AAGCT` in the second
interesting interval. -/
@[expose] def tab1DisplayedOptBWT : List (WithBot DNA) :=
  [↑DNA.T, ↑DNA.T, ↑DNA.A, ↑DNA.A, ↑DNA.A, ↑DNA.A, ↑DNA.A,
   ↑DNA.A, ↑DNA.A, ↑DNA.G, ↑DNA.C, ↑DNA.T,
   ↑DNA.T, ↑DNA.C, ↑DNA.C, ⊥, ↑DNA.G, ↑DNA.G,
   ↑DNA.C, ↑DNA.A, ⊥, ⊥, ⊥, ↑DNA.T,
   ↑DNA.C, ↑DNA.A, ↑DNA.A, ↑DNA.A, ↑DNA.G, ↑DNA.G, ⊥, ⊥, ⊥]

/-- `optBWT tab1Collection` matches `tab1ExpectedAlgoOptBWT` (`AACGT`, `main.tex:406`) verbatim. -/
theorem tab1_optBWT_eq : optBWT tab1Collection = tab1ExpectedAlgoOptBWT := by
  rw [optBWT_eq_algoOpt, sapIntervals_eq_splitBySap, tab1_mdolBWT_eq, tab1_sapArray_eq]
  change algoOpt ([
    [↑DNA.A, ↑DNA.A, ↑DNA.T, ↑DNA.A, ↑DNA.T, ↑DNA.A, ↑DNA.A],
    [↑DNA.G, ↑DNA.A, ↑DNA.A, ↑DNA.C, ↑DNA.T],
    [↑DNA.C, ↑DNA.T], [↑DNA.C], [⊥], [↑DNA.G, ↑DNA.G], [↑DNA.C], [↑DNA.A],
    [⊥], [⊥], [⊥], [↑DNA.T], [↑DNA.A, ↑DNA.C], [↑DNA.A, ↑DNA.A],
    [↑DNA.G, ↑DNA.G], [⊥], [⊥], [⊥]].map parikhVec) = tab1ExpectedAlgoOptBWT
  rw [algoOpt_eq_finish_foldl]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  rw [processParikh_empty_nil _ (by decide)]
  rw [processParikh_stack_push [] _ [] _ (by decide)]
  rw [processParikh_stack_push [] _ _ _ (by decide)]
  rw [processParikh_stack_inter_singleton_empty [] _ _ _ (↑DNA.C) (by decide) (by decide)]
  rw [flushStackBWT_cons_cons_dna (↑DNA.T) []] <;> try decide
  rw [flushStackBWT_cons_cons_dna (↑DNA.A) [↑DNA.C, ↑DNA.G]] <;> try decide
  rw [flushStackBWT_singleton_dna [↑DNA.T]] <;> try decide
  rw [processParikh_empty_singleton _ _ ⊥ (by decide)]
  rw [processParikh_empty_singleton _ _ (↑DNA.G) (by decide)]
  rw [processParikh_empty_singleton _ _ (↑DNA.C) (by decide)]
  rw [processParikh_empty_singleton _ _ (↑DNA.A) (by decide)]
  rw [processParikh_empty_singleton _ _ ⊥ (by decide)]
  rw [processParikh_empty_singleton _ _ ⊥ (by decide)]
  rw [processParikh_empty_singleton _ _ ⊥ (by decide)]
  rw [processParikh_empty_singleton _ _ (↑DNA.T) (by decide)]
  rw [processParikh_empty_miss _ _ (↑DNA.T) (by decide) (by rfl) (by decide)]
  rw [processParikh_stack_inter_singleton_empty _ _ [] _ (↑DNA.A) (by decide) (by decide)]
  rw [flushStackBWT_singleton_dna [↑DNA.C]] <;> decide

/-- `optBWT tab1Collection` achieves `16` runs. -/
theorem tab1_optBWT_numRuns : numRuns (optBWT tab1Collection) = 16 := by
  rw [tab1_optBWT_eq]
  rfl

/-- Computing Algorithm 1 from `reducedSapArray tab1Collection` gives the identical output. -/
theorem tab1_optBWT_from_reducedSap :
    optBWTFromReducedSap tab1Collection = optBWT tab1Collection :=
  optBWT_of_reducedSap_eq_optBWT tab1Collection

/-- Explicit permutation `[4, 2, 3, 1, 0, 5, 6]` realizing Table 1's displayed `optBWT`
(`AAGCT`, `main.tex:371`). -/
@[expose] def tab1DisplayedPerm : Equiv.Perm (Fin 7) :=
  permOfOrderList [4, 2, 3, 1, 0, 5, 6] (by decide)

/-- Explicit permutation `[4, 2, 3, 1, 5, 0, 6]` realizing Table 1's alternative optimal BWT
(`AACGT`, `main.tex:406`). -/
@[expose] def tab1AltPerm : Equiv.Perm (Fin 7) :=
  permOfOrderList [4, 2, 3, 1, 5, 0, 6] (by decide)

/-- Both Table 1's displayed `AAGCT` BWT and the alternative `AACGT` BWT (`main.tex:371, 406`)
are realized by input permutations and achieve the exact minimum of `16` runs over all
permutations of `tab1Collection`. -/
theorem tab1_both_optimal_realized :
    mdolBWT (tab1Collection ∘ tab1DisplayedPerm) = tab1DisplayedOptBWT ∧
      mdolBWT (tab1Collection ∘ tab1AltPerm) = optBWT tab1Collection ∧
      numRuns tab1DisplayedOptBWT = 16 ∧
      ∀ π : Equiv.Perm (Fin 7), 16 ≤ numRuns (mdolBWT (tab1Collection ∘ π)) := by
  refine ⟨?_, ?_, rfl, fun π ↦ ?_⟩
  · rw [mdolBWT_eq_map, sortedSuffixList_eq_insertionSort]
    rfl
  · rw [tab1_optBWT_eq, mdolBWT_eq_map, sortedSuffixList_eq_insertionSort]
    rfl
  · rw [← tab1_optBWT_numRuns]
    exact optBWT_optimal tab1Collection π

end Table1Example

section SAISAndBCRWitnesses

/-- Concrete witness of SAIS SAP-propagation (`Section 3.2`) on `fig1Collection`: inducing `C`
from the `T`-SAP-interval (`[C, C, C]`) produces the 3-element `CT`-SAP-interval. -/
theorem fig1_sais_propagation_CT :
    suffixGroup fig1Collection [.C, .T] =
        induceStep fig1Collection .C (suffixGroup fig1Collection [.T]) ∧
      (sapIntervalOf fig1Collection [.C, .T]).length = 3 := by
  refine ⟨sais_sap_propagation fig1Collection .C [.T], ?_⟩
  rw [sapIntervalOf_eq_map, suffixGroup_eq_filter, sortedSuffixList_eq_insertionSort]
  rfl

/-- Concrete witness of BCR base step and completion (`Section 3.3`) on `fig1Collection`:
`maxStringLen = 4`, `bcrBWT 0 = AATTT`, `bcrSAP 0 = 01111`, and iteration `4` recovers `mdolBWT`,
`sapArray`, and `reducedSapArray`. -/
theorem fig1_bcr_witness :
    maxStringLen fig1Collection = 4 ∧
      bcrBWT fig1Collection 0 = [↑DNA.A, ↑DNA.A, ↑DNA.T, ↑DNA.T, ↑DNA.T] ∧
      bcrSAP fig1Collection 0 = [false, true, true, true, true] ∧
      bcrBWT fig1Collection 4 = mdolBWT fig1Collection ∧
      bcrSAP fig1Collection 4 = sapArray fig1Collection ∧
      bcrReducedSAP fig1Collection 4 = reducedSapArray fig1Collection := by
  refine ⟨by decide, ?_, ?_,
    bcr_complete_bwt fig1Collection (by decide),
    bcr_complete_sap fig1Collection (by decide),
    bcr_complete_reducedSap fig1Collection (by decide)⟩
  · rw [bcr_base_zero_bwt_eq_map]
    rfl
  · rw [bcr_base_zero_sap]
    rfl

/-- Concrete witness of operational BCR step `j = 1` (`Section 3.3`, `main.tex:457-460`) on
`fig1Collection`: inserting slice 1 (`G, A` before `A` and `C, C, C` before `T`) merges into
`BWT_1 = AATTTGACCC`, `SAP_1 = 0111101011`, and zeroes the monochromatic `T`-interval in
`SAP_{red,1} = 0111101000`. -/
theorem fig1_bcr_step1_witness :
    bcrBWT fig1Collection 1 =
        [↑DNA.A, ↑DNA.A, ↑DNA.T, ↑DNA.T, ↑DNA.T, ↑DNA.G, ↑DNA.A, ↑DNA.C, ↑DNA.C, ↑DNA.C] ∧
      bcrSAP fig1Collection 1 =
        [false, true, true, true, true, false, true, false, true, true] ∧
      bcrReducedSAP fig1Collection 1 =
        [false, true, true, true, true, false, true, false, false, false] := by
  have hbwt : bcrBWT fig1Collection 1 =
      [↑DNA.A, ↑DNA.A, ↑DNA.T, ↑DNA.T, ↑DNA.T, ↑DNA.G, ↑DNA.A, ↑DNA.C, ↑DNA.C, ↑DNA.C] := by
    rw [bcrBWT_eq_spec, bcrSortedSuffixes_eq, sortedSuffixList_eq_insertionSort]
    rfl
  have hsap : bcrSAP fig1Collection 1 =
      [false, true, true, true, true, false, true, false, true, true] := by
    rw [bcrSAP_eq_spec, bcrSortedSuffixes_eq, sortedSuffixList_eq_insertionSort]
    rfl
  refine ⟨hbwt, hsap, ?_⟩
  rw [bcrReducedSAP_eq_spec, bcrSapIntervals_eq, hbwt, hsap]
  rfl

/-- Concrete witness of SAIS L/S-type classification and bucket ordering (`Section 3.2`,
`main.tex:449`) on `tab1Collection`: in the `C`-bucket, `CACAA` (`(1, 0)`) is L-type while
`CGAGT` (`(4, 0)`) is S-type, so `CACAA` precedes `CGAGT`. -/
theorem tab1_ls_type_witness :
    isLType tab1Collection ⟨1, ⟨0, by decide⟩⟩ = true ∧
      isSType tab1Collection ⟨4, ⟨0, by decide⟩⟩ = true ∧
      termSuffix tab1Collection ⟨1, ⟨0, by decide⟩⟩ <
        termSuffix tab1Collection ⟨4, ⟨0, by decide⟩⟩ := by
  refine ⟨by decide, by decide, ?_⟩
  exact lType_lt_sType_same_head tab1Collection rfl rfl (by decide) (by decide)

end SAISAndBCRWitnesses

end Papers.arxiv_2212_01156
