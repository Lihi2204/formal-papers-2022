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

public import Papers.arxiv_2206_08993.FlatOp
public import Papers.arxiv_2206_08993.RecursiveKKD

/-!
# Direct and Recursive Definitions of $\Psi_\alpha$ and $\Phi_\alpha$

This module formalizes Section 3 (*Describing the maps*, lines 765–955)
and the recursive definitions and equivalence lemmas of Section 7 (*Recursive descriptions of the
maps*, lines 2895–3480) of Jianping Pan and Tianyi Yu, *A bijection
between $K$-Kohnert diagrams and reverse set-valued tableaux* (`arXiv:2206.08993`,
`main.tex`).

## Main declarations

- `replaceCellInCol`, `sharpCellOp`, `flatCellOp`, `sharpCellsList`, `flatCellsList`,
  `sharpDiagOp`, `flatDiagOp`: Section 3 sweep operators $\sharp_G$ (right-to-left columns,
  bottom-to-top rows) and $\flat_E$ (left-to-right columns, top-to-bottom rows) on
  `kohnertDiagrams α`.
- `psiMapOpt`, `psiMap`, `phiMapOpt`, `phiMap`: Section 3 maps
  $\Psi_\alpha(D) = (L, (K \cup G) \setminus L)$ and $\Phi_\alpha(T) = (K, (L \cup E) \setminus K)$.
- `sharpDiagRecAux`, `sharpDiagRec`, `flatDiagRecAux`, `flatDiagRec`,
  `sharpDiagRec_eq_sharpDiagOp`, `flatDiagRec_eq_flatDiagOp`: Section 7 recursive descriptions of
  $\sharp_G$ and $\flat_E$ and their equivalence to the Section 3 sweep definitions.
- `psiRecAux`, `psiRec`, `phiRecAux`, `phiRec`, `psiRecAux_eq_psiMapOpt`, `psiRec_eq_psiMapOpt`,
  `phiRecAux_eq_phiMapOpt`, `phiRec_eq_phiMapOpt`: Section 7 recursive descriptions of $\Psi_\alpha$
  and $\Phi_\alpha$ and their equivalence to the Section 3 definitions.

## Source correspondence

Complete coverage of Section 3 (`\label{section.maps}`, lines 765–955) and the recursive
definitions/equivalences of Section 7 (`\label{section.recursive}`, lines 2895–3480) of
`main.tex` inside `namespace Papers.arxiv_2206_08993`:
- Subsection 3.1 ($\sharp_G$ and $\Psi_\alpha$, lines 778–862): `sharpDiagOp`, `psiMapOpt`,
  `psiMap`.
- Subsection 3.2 ($\flat_E$ and $\Phi_\alpha$, lines 864–955): `flatDiagOp`, `phiMapOpt`, `phiMap`.
- Subsection 7.1 (recursive $\sharp_G$ & $\Psi_\alpha$, lines 2908–3163): `sharpDiagRec`,
  `sharpDiagRec_eq_sharpDiagOp`, `psiRec`, `psiRec_eq_psiMapOpt`.
- Subsection 7.2 (recursive $\flat_E$ & $\Phi_\alpha$, lines 3229–3488): `flatDiagRec`,
  `flatDiagRec_eq_flatDiagOp`, `phiRec`, `phiRec_eq_phiMapOpt`.

## Formalization Notes

- Subsection 3.2 (`main.tex` lines 875, 882, 883, 885) writes $G$ and $\flat_G$ in place of $E$
  and $\flat_E$ after introducing $E$ on lines 870–873.
- Subsection 7.2 (`main.tex` line 3265) writes $r' < r$ instead of $r' \geqslant r$ in the
  column-shift equivalence for $\flat_E$, and line 3301 writes $\Phi_\gamma(T)$ instead of
  $\Phi_\alpha(D)$.
-/

@[expose] public section

namespace Papers.arxiv_2206_08993

open KeyPolynomial

/-! ### Section 3: Column Sweep Operators and Maps $\Psi_\alpha$, $\Phi_\alpha$ -/

section DirectMaps

variable {n : ℕ}

/-- Replace cell `(old, c)` with `(new, c)` in column `c` of a diagram `K`. -/
def replaceCellInCol (K : Diagram n) (c : ℕ) (old new : Fin n) : Diagram n :=
  insert (new, c) (K.erase (old, c))

/-- Defining equation for `replaceCellInCol`. -/
theorem replaceCellInCol_def (K : Diagram n) (c : ℕ) (old new : Fin n) :
    replaceCellInCol K c old new = insert (new, c) (K.erase (old, c)) := rfl

@[simp] lemma replaceCellInCol_zero (K : Diagram n) (old new : Fin n) :
    replaceCellInCol K 0 old new = replaceColZero K old new := by
  ext ⟨r, c⟩
  cases c with
  | zero =>
    simp only [replaceCellInCol_def, Finset.mem_insert, Prod.mk.injEq, and_true, Finset.mem_erase,
      ne_eq, mem_replaceColZero_zero]
  | succ c =>
    simp [replaceCellInCol_def, Finset.mem_insert, Finset.mem_erase]

@[simp] lemma replaceCellInCol_consColZero_succ (K₁ : Finset (Fin n)) (d : Diagram n) (c : ℕ)
    (old new : Fin n) :
    replaceCellInCol (consDiagramColZero K₁ d) (c + 1) old new =
      consDiagramColZero K₁ (replaceCellInCol d c old new) := by
  ext ⟨r, m⟩
  cases m with
  | zero => simp [replaceCellInCol_def, Finset.mem_insert, Finset.mem_erase]
  | succ m =>
    simp only [replaceCellInCol_def, Finset.mem_insert, Prod.mk.injEq, Nat.add_right_cancel_iff,
      Finset.mem_erase, ne_eq, mem_consDiagramColZero_succ]

/-- Single-cell upward $\sharp$ step at `(r, c)`: for `K ∈ kohnertDiagrams α`, finds the largest
`r' ∈ diagramColSet K c` with `r' ≤ r` such that `replaceCellInCol K c r' r ∈ kohnertDiagrams α`,
and returns `some (replaceCellInCol K c r' r)`. -/
def sharpCellOp (α : Fin n → ℕ) (p : Fin n × ℕ) (K : Diagram n) : Option (Diagram n) :=
  if (kohnertLabel α K).isSome then
    let S := (diagramColSet K p.2).filter fun r' ↦
      r' ≤ p.1 ∧ (kohnertLabel α (replaceCellInCol K p.2 r' p.1)).isSome
    if h : S.Nonempty then
      some (replaceCellInCol K p.2 (S.max' h) p.1)
    else
      none
  else
    none

/-- Defining equation for `sharpCellOp`. -/
theorem sharpCellOp_def (α : Fin n → ℕ) (p : Fin n × ℕ) (K : Diagram n) :
    sharpCellOp α p K =
      if (kohnertLabel α K).isSome then
        let S := (diagramColSet K p.2).filter fun r' ↦
          r' ≤ p.1 ∧ (kohnertLabel α (replaceCellInCol K p.2 r' p.1)).isSome
        if h : S.Nonempty then
          some (replaceCellInCol K p.2 (S.max' h) p.1)
        else
          none
      else
        none := rfl

/-- Single-cell downward $\flat$ step at `(r, c)`: for `K ∈ kohnertDiagrams α`, finds the smallest
`r' ∈ diagramColSet K c` with `r ≤ r'` such that `replaceCellInCol K c r' r ∈ kohnertDiagrams α`,
and returns `some (replaceCellInCol K c r' r)`. -/
def flatCellOp (α : Fin n → ℕ) (p : Fin n × ℕ) (K : Diagram n) : Option (Diagram n) :=
  if (kohnertLabel α K).isSome then
    let S := (diagramColSet K p.2).filter fun r' ↦
      p.1 ≤ r' ∧ (kohnertLabel α (replaceCellInCol K p.2 r' p.1)).isSome
    if h : S.Nonempty then
      some (replaceCellInCol K p.2 (S.min' h) p.1)
    else
      none
  else
    none

/-- Defining equation for `flatCellOp`. -/
theorem flatCellOp_def (α : Fin n → ℕ) (p : Fin n × ℕ) (K : Diagram n) :
    flatCellOp α p K =
      if (kohnertLabel α K).isSome then
        let S := (diagramColSet K p.2).filter fun r' ↦
          p.1 ≤ r' ∧ (kohnertLabel α (replaceCellInCol K p.2 r' p.1)).isSome
        if h : S.Nonempty then
          some (replaceCellInCol K p.2 (S.min' h) p.1)
        else
          none
      else
        none := rfl

@[simp] lemma sharpCellOp_zero (α : Fin n → ℕ) (g : Fin n) (K : Diagram n) :
    sharpCellOp α (g, 0) K = (sharpOp α g K).map Prod.fst := by
  simp only [sharpCellOp, sharpOp_def, replaceCellInCol_zero]
  by_cases hk : (kohnertLabel α K).isSome
  · rw [ite_eq_left hk, ite_eq_left hk]
    by_cases hS : (sharpCandidates α g K).Nonempty
    · have hS' : ((diagramColSet K 0).filter fun k ↦
          k ≤ g ∧ (kohnertLabel α (replaceColZero K k g)).isSome).Nonempty := hS
      rw [dite_eq_left hS', dite_eq_left hS]; rfl
    · have hS' : ¬ ((diagramColSet K 0).filter fun k ↦
          k ≤ g ∧ (kohnertLabel α (replaceColZero K k g)).isSome).Nonempty := hS
      rw [dite_eq_right hS', dite_eq_right hS]; rfl
  · simp [hk]

@[simp] lemma flatCellOp_zero (α : Fin n → ℕ) (e : Fin n) (K : Diagram n) :
    flatCellOp α (e, 0) K = (flatOp α e K).map Prod.fst := by
  simp only [flatCellOp, flatOp_def, replaceCellInCol_zero]
  by_cases hk : (kohnertLabel α K).isSome
  · rw [ite_eq_left hk, ite_eq_left hk]
    by_cases hS : (flatCandidates α e K).Nonempty
    · have hS' : ((diagramColSet K 0).filter fun g ↦
          e ≤ g ∧ (kohnertLabel α (replaceColZero K g e)).isSome).Nonempty := hS
      rw [dite_eq_left hS', dite_eq_left hS]; rfl
    · have hS' : ¬ ((diagramColSet K 0).filter fun g ↦
          e ≤ g ∧ (kohnertLabel α (replaceColZero K g e)).isSome).Nonempty := hS
      rw [dite_eq_right hS', dite_eq_right hS]; rfl
  · simp [hk]

lemma sharpCellOp_consColZero_succ {α : Fin n → ℕ} {K₁ : Finset (Fin n)}
    (hK : SubsetBruhatLe K₁ (compSupport α)) (d : Diagram n) (r : Fin n) (c : ℕ) :
    sharpCellOp α (r, c + 1) (consDiagramColZero K₁ d) =
      (sharpCellOp (peelComp (compMaxBelow α K₁)) (r, c) d).map (consDiagramColZero K₁) := by
  let γ := peelComp (compMaxBelow α K₁)
  have hlbl_d : (kohnertLabel α (consDiagramColZero K₁ d)).isSome =
      (kohnertLabel γ d).isSome := by
    apply Bool.eq_iff_iff.mpr
    rw [isSome_kohnertLabel_iff, isSome_kohnertLabel_iff,
      mem_kohnertDiagrams_consColZero_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hK, h⟩⟩
  have hS_eq :
      ((diagramColSet (consDiagramColZero K₁ d) (c + 1)).filter fun r' ↦
        r' ≤ r ∧
          (kohnertLabel α (replaceCellInCol (consDiagramColZero K₁ d) (c + 1) r' r)).isSome) =
      ((diagramColSet d c).filter fun r' ↦
        r' ≤ r ∧ (kohnertLabel γ (replaceCellInCol d c r' r)).isSome) := by
    ext r'
    simp only [Finset.mem_filter, diagramColSet_consDiagramColZero_succ,
      replaceCellInCol_consColZero_succ]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [isSome_kohnertLabel_iff, isSome_kohnertLabel_iff,
      mem_kohnertDiagrams_consColZero_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hK, h⟩⟩
  simp only [sharpCellOp, hlbl_d, hS_eq]
  split_ifs with hk hS
  · simp only [γ, replaceCellInCol_consColZero_succ, Option.map_some]
  · rfl
  · rfl

lemma flatCellOp_consColZero_succ {α : Fin n → ℕ} {K₁ : Finset (Fin n)}
    (hK : SubsetBruhatLe K₁ (compSupport α)) (d : Diagram n) (r : Fin n) (c : ℕ) :
    flatCellOp α (r, c + 1) (consDiagramColZero K₁ d) =
      (flatCellOp (peelComp (compMaxBelow α K₁)) (r, c) d).map (consDiagramColZero K₁) := by
  let γ := peelComp (compMaxBelow α K₁)
  have hlbl_d : (kohnertLabel α (consDiagramColZero K₁ d)).isSome =
      (kohnertLabel γ d).isSome := by
    apply Bool.eq_iff_iff.mpr
    rw [isSome_kohnertLabel_iff, isSome_kohnertLabel_iff,
      mem_kohnertDiagrams_consColZero_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hK, h⟩⟩
  have hS_eq :
      ((diagramColSet (consDiagramColZero K₁ d) (c + 1)).filter fun r' ↦
        r ≤ r' ∧
          (kohnertLabel α (replaceCellInCol (consDiagramColZero K₁ d) (c + 1) r' r)).isSome) =
      ((diagramColSet d c).filter fun r' ↦
        r ≤ r' ∧ (kohnertLabel γ (replaceCellInCol d c r' r)).isSome) := by
    ext r'
    simp only [Finset.mem_filter, diagramColSet_consDiagramColZero_succ,
      replaceCellInCol_consColZero_succ]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [isSome_kohnertLabel_iff, isSome_kohnertLabel_iff,
      mem_kohnertDiagrams_consColZero_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hK, h⟩⟩
  simp only [flatCellOp, hlbl_d, hS_eq]
  split_ifs with hk hS
  · simp only [γ, replaceCellInCol_consColZero_succ, Option.map_some]
  · rfl
  · rfl

/-- Column-`c` cells of `G` ordered from bottom to top (`0` to `n - 1`). -/
def colCellsBottomToTop (G : Diagram n) (c : ℕ) : List (Fin n × ℕ) :=
  ((List.finRange n).filter fun r ↦ (r, c) ∈ G).map fun r ↦ (r, c)

/-- Column-`c` cells of `E` ordered from top to bottom (`n - 1` down to `0`). -/
def colCellsTopToBottom (E : Diagram n) (c : ℕ) : List (Fin n × ℕ) :=
  ((List.finRange n).reverse.filter fun r ↦ (r, c) ∈ E).map fun r ↦ (r, c)

/-- Cells of `G` ordered right-to-left by column and bottom-to-top within each column. -/
def sharpCellsList (G : Diagram n) : List (Fin n × ℕ) :=
  (List.range ((G.image Prod.snd).sup id + 1)).reverse.flatMap (colCellsBottomToTop G)

@[simp] lemma sharpCellsList_empty : sharpCellsList (∅ : Diagram n) = [] := by
  simp [sharpCellsList, colCellsBottomToTop]

/-- Cells of `E` ordered left-to-right by column and top-to-bottom within each column. -/
def flatCellsList (E : Diagram n) : List (Fin n × ℕ) :=
  (List.range ((E.image Prod.snd).sup id + 1)).flatMap (colCellsTopToBottom E)

@[simp] lemma flatCellsList_empty : flatCellsList (∅ : Diagram n) = [] := by
  simp [flatCellsList, colCellsTopToBottom]

/-- Multi-cell upward operator $\sharp_G$ acting on `K ∈ kohnertDiagrams α`: iterates over cells
of `G` from right to left and bottom to top within each column, applying `sharpCellOp α`. -/
def sharpDiagOp (α : Fin n → ℕ) (G K : Diagram n) : Option (Diagram n) :=
  if (kohnertLabel α K).isSome then
    (sharpCellsList G).foldlM (fun D p ↦ sharpCellOp α p D) K
  else
    none

/-- Defining equation for `sharpDiagOp`. -/
theorem sharpDiagOp_def (α : Fin n → ℕ) (G K : Diagram n) :
    sharpDiagOp α G K =
      if (kohnertLabel α K).isSome then
        (sharpCellsList G).foldlM (fun D p ↦ sharpCellOp α p D) K
      else
        none := rfl

/-- Multi-cell downward operator $\flat_E$ acting on `K ∈ kohnertDiagrams α`: iterates over cells
of `E` from left to right and top to bottom within each column, applying `flatCellOp α`. -/
def flatDiagOp (α : Fin n → ℕ) (E K : Diagram n) : Option (Diagram n) :=
  if (kohnertLabel α K).isSome then
    (flatCellsList E).foldlM (fun D p ↦ flatCellOp α p D) K
  else
    none

/-- Defining equation for `flatDiagOp`. -/
theorem flatDiagOp_def (α : Fin n → ℕ) (E K : Diagram n) :
    flatDiagOp α E K =
      if (kohnertLabel α K).isSome then
        (flatCellsList E).foldlM (fun D p ↦ flatCellOp α p D) K
      else
        none := rfl

/-- Partial map $\Psi_\alpha$ on diagram pairs: for `D = (K, G)`, computes `L = \sharp_G(K)` and
returns `some (L, (K \cup G) \setminus L)`. -/
def psiMapOpt (α : Fin n → ℕ) (D : DiagramPair n) : Option (DiagramPair n) :=
  (sharpDiagOp α D.ghost D.kohnert).map fun L ↦
    ⟨L, D.cells \ L, Finset.disjoint_sdiff⟩

/-- Defining equation for `psiMapOpt`. -/
theorem psiMapOpt_def (α : Fin n → ℕ) (D : DiagramPair n) :
    psiMapOpt α D =
      (sharpDiagOp α D.ghost D.kohnert).map fun L ↦
        ⟨L, D.cells \ L, Finset.disjoint_sdiff⟩ := rfl

/-- Totalized map $\Psi_\alpha : \mathrm{DiagramPair}\ n \to \mathrm{DiagramPair}\ n$,
agreeing with `psiMapOpt α D` whenever defined (in particular on all `D ∈ kKohnertDiagrams α`). -/
def psiMap (α : Fin n → ℕ) (D : DiagramPair n) : DiagramPair n :=
  (psiMapOpt α D).getD D

/-- Defining equation for `psiMap`. -/
theorem psiMap_def (α : Fin n → ℕ) (D : DiagramPair n) :
    psiMap α D = (psiMapOpt α D).getD D := rfl

/-- Partial map $\Phi_\alpha$ on diagram pairs: for `T = (L, E)`, computes `K = \flat_E(L)` and
returns `some (K, (L \cup E) \setminus K)`. -/
def phiMapOpt (α : Fin n → ℕ) (T : DiagramPair n) : Option (DiagramPair n) :=
  (flatDiagOp α T.ghost T.kohnert).map fun K ↦
    ⟨K, T.cells \ K, Finset.disjoint_sdiff⟩

/-- Defining equation for `phiMapOpt`. -/
theorem phiMapOpt_def (α : Fin n → ℕ) (T : DiagramPair n) :
    phiMapOpt α T =
      (flatDiagOp α T.ghost T.kohnert).map fun K ↦
        ⟨K, T.cells \ K, Finset.disjoint_sdiff⟩ := rfl

/-- Totalized map $\Phi_\alpha : \mathrm{DiagramPair}\ n \to \mathrm{DiagramPair}\ n$,
agreeing with `phiMapOpt α T` whenever defined (in particular on all
`T ∈ (rsvtOfComp α).image (toDiagramPair n)`). -/
def phiMap (α : Fin n → ℕ) (T : DiagramPair n) : DiagramPair n :=
  (phiMapOpt α T).getD T

/-- Defining equation for `phiMap`. -/
theorem phiMap_def (α : Fin n → ℕ) (T : DiagramPair n) :
    phiMap α T = (phiMapOpt α T).getD T := rfl

end DirectMaps

/-! ### Section 7: Recursive Descriptions and Equivalence to Section 3 Definitions -/

section RecursiveMaps

variable {n : ℕ}

private lemma sharpList_mem_and_shiftLeft {α : Fin n → ℕ} {gs ks : List (Fin n)} {K Dm : Diagram n}
    (h : sharpList α gs K = some (Dm, ks)) :
    Dm ∈ kohnertDiagrams α ∧ shiftDiagramLeft Dm = shiftDiagramLeft K := by
  induction gs generalizing K ks with
  | nil =>
    rw [sharpList_nil] at h; split_ifs at h with hk
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
    exact ⟨isSome_kohnertLabel_iff.mp hk, rfl⟩
  | cons g gs ih =>
    rw [sharpList_cons, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨D₁, k⟩, hop, hmap⟩
    rcases Option.map_eq_some_iff.mp hmap with ⟨⟨Dm', ks'⟩, hrec, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rcases sharpOp_eq_some_iff.mp hop with ⟨_, _, _, rfl, _, _⟩
    obtain ⟨hDm, hsh⟩ := ih hrec
    exact ⟨hDm, hsh.trans (shiftDiagramLeft_replaceColZero _ _ _)⟩

private lemma flatList_mem_and_shiftLeft {α : Fin n → ℕ} {es gs : List (Fin n)} {K Dm : Diagram n}
    (h : flatList α es K = some (Dm, gs)) :
    Dm ∈ kohnertDiagrams α ∧ shiftDiagramLeft Dm = shiftDiagramLeft K := by
  induction es generalizing K gs with
  | nil =>
    rw [flatList_nil] at h; split_ifs at h with hk
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
    exact ⟨isSome_kohnertLabel_iff.mp hk, rfl⟩
  | cons e es ih =>
    rw [flatList_cons, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨D₁, g⟩, hop, hmap⟩
    rcases Option.map_eq_some_iff.mp hmap with ⟨⟨Dm', gs'⟩, hrec, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rcases flatOp_eq_some_iff.mp hop with ⟨_, _, _, rfl, _, _⟩
    obtain ⟨hDm, hsh⟩ := ih hrec
    exact ⟨hDm, hsh.trans (shiftDiagramLeft_replaceColZero _ _ _)⟩

private lemma sharpList_foldlM_zero (α : Fin n → ℕ) (rs : List (Fin n)) (K : Diagram n) :
    (if (kohnertLabel α K).isSome then
      (rs.map fun r ↦ (r, 0)).foldlM (fun D p ↦ sharpCellOp α p D) K
    else none) = (sharpList α rs K).map Prod.fst := by
  induction rs generalizing K with
  | nil =>
    simp only [List.map_nil, List.foldlM_nil, sharpList_nil]
    split_ifs <;> rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.foldlM_cons, sharpList_cons, sharpCellOp_zero]
    by_cases hk : (kohnertLabel α K).isSome
    · rw [ite_eq_left hk]
      cases hsh : sharpOp α r K with
      | none => simp
      | some p =>
        rcases p with ⟨D₁, k⟩
        have hk₁ : (kohnertLabel α D₁).isSome :=
          isSome_kohnertLabel_iff.mpr (sharpOp_eq_some_iff.mp hsh).2.2.2.2.1
        simp only [Option.map_some]
        dsimp only [Bind.bind, Option.bind]
        have h1 := ih D₁
        rw [ite_eq_left hk₁] at h1
        rw [h1]
        cases sharpList α rs D₁ <;> rfl
    · rw [ite_eq_right hk]
      have hnone : sharpOp α r K = none := by
        rw [sharpOp_def, ite_eq_right hk]
      simp [hnone]

private lemma flatList_foldlM_zero (α : Fin n → ℕ) (rs : List (Fin n)) (K : Diagram n) :
    (if (kohnertLabel α K).isSome then
      (rs.map fun r ↦ (r, 0)).foldlM (fun D p ↦ flatCellOp α p D) K
    else none) = (flatList α rs K).map Prod.fst := by
  induction rs generalizing K with
  | nil =>
    simp only [List.map_nil, List.foldlM_nil, flatList_nil]
    split_ifs <;> rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.foldlM_cons, flatList_cons, flatCellOp_zero]
    by_cases hk : (kohnertLabel α K).isSome
    · rw [ite_eq_left hk]
      cases hfl : flatOp α r K with
      | none => simp
      | some p =>
        rcases p with ⟨D₁, g⟩
        have hk₁ : (kohnertLabel α D₁).isSome :=
          isSome_kohnertLabel_iff.mpr (flatOp_eq_some_iff.mp hfl).2.2.2.2.1
        simp only [Option.map_some]
        dsimp only [Bind.bind, Option.bind]
        have h1 := ih D₁
        rw [ite_eq_left hk₁] at h1
        rw [h1]
        cases flatList α rs D₁ <;> rfl
    · rw [ite_eq_right hk]
      have hnone : flatOp α r K = none := by
        rw [flatOp_def, ite_eq_right hk]
      simp [hnone]

private lemma foldlM_colCellsBottomToTop_consColZero_succ {α : Fin n → ℕ} {K₁ : Finset (Fin n)}
    (hK : SubsetBruhatLe K₁ (compSupport α)) (G : Diagram n) (c : ℕ) (d : Diagram n) :
    (colCellsBottomToTop G (c + 1)).foldlM (fun D p ↦ sharpCellOp α p D)
        (consDiagramColZero K₁ d) =
      ((colCellsBottomToTop (shiftDiagramLeft G) c).foldlM
        (fun D p ↦ sharpCellOp (peelComp (compMaxBelow α K₁)) p D) d).map
        (consDiagramColZero K₁) := by
  have hlist : colCellsBottomToTop G (c + 1) =
      (colCellsBottomToTop (shiftDiagramLeft G) c).map fun p ↦ (p.1, p.2 + 1) := by
    simp only [colCellsBottomToTop, mem_shiftDiagramLeft_iff, List.map_map, Function.comp_def]
  rw [hlist]
  clear hlist
  set ps := colCellsBottomToTop (shiftDiagramLeft G) c
  have hps : ∀ p ∈ ps, p.2 = c := by
    intro p hp
    simp only [ps, colCellsBottomToTop, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨r, _, rfl⟩; rfl
  clear_value ps
  induction ps generalizing d with
  | nil => simp
  | cons p ps ih =>
    have hpc : p.2 = c := hps p (List.mem_cons_self)
    rcases p with ⟨r, c₀⟩
    subst hpc
    simp only [List.map_cons, List.foldlM_cons, sharpCellOp_consColZero_succ hK]
    cases h1 : sharpCellOp (peelComp (compMaxBelow α K₁)) (r, c₀) d with
    | none => simp
    | some d₁ =>
      simp only [Option.map_some]
      exact ih d₁ fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)

private lemma foldlM_colCellsTopToBottom_consColZero_succ {α : Fin n → ℕ} {K₁ : Finset (Fin n)}
    (hK : SubsetBruhatLe K₁ (compSupport α)) (E : Diagram n) (c : ℕ) (d : Diagram n) :
    (colCellsTopToBottom E (c + 1)).foldlM (fun D p ↦ flatCellOp α p D)
        (consDiagramColZero K₁ d) =
      ((colCellsTopToBottom (shiftDiagramLeft E) c).foldlM
        (fun D p ↦ flatCellOp (peelComp (compMaxBelow α K₁)) p D) d).map
        (consDiagramColZero K₁) := by
  have hlist : colCellsTopToBottom E (c + 1) =
      (colCellsTopToBottom (shiftDiagramLeft E) c).map fun p ↦ (p.1, p.2 + 1) := by
    simp only [colCellsTopToBottom, mem_shiftDiagramLeft_iff, List.map_map, Function.comp_def]
  rw [hlist]
  clear hlist
  set ps := colCellsTopToBottom (shiftDiagramLeft E) c
  have hps : ∀ p ∈ ps, p.2 = c := by
    intro p hp
    simp only [ps, colCellsTopToBottom, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨r, _, rfl⟩; rfl
  clear_value ps
  induction ps generalizing d with
  | nil => simp
  | cons p ps ih =>
    have hpc : p.2 = c := hps p (List.mem_cons_self)
    rcases p with ⟨r, c₀⟩
    subst hpc
    simp only [List.map_cons, List.foldlM_cons, flatCellOp_consColZero_succ hK]
    cases h1 : flatCellOp (peelComp (compMaxBelow α K₁)) (r, c₀) d with
    | none => simp
    | some d₁ =>
      simp only [Option.map_some]
      exact ih d₁ fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)

/-- Column-recursive definition of $\sharp_G(K)$ with column-depth fuel `m`. -/
def sharpDiagRecAux : ℕ → (Fin n → ℕ) → Diagram n → Diagram n → Option (Diagram n)
  | 0, α, G, K => if (kohnertLabel α K).isSome ∧ G = ∅ then some K else none
  | m + 1, α, G, K =>
    if (kohnertLabel α K).isSome then
      let K₁ := diagramColSet K 0
      let d := shiftDiagramLeft K
      let G_ge2 := shiftDiagramLeft G
      let gs := (List.finRange n).filter fun r ↦ (r, 0) ∈ G
      (sharpDiagRecAux m (peelComp (compMaxBelow α K₁)) G_ge2 d).bind fun d' ↦
        (sharpList α gs (consDiagramColZero K₁ d')).map Prod.fst
    else
      none

/-- Column-recursive description of $\sharp_G(K)$. -/
def sharpDiagRec (α : Fin n → ℕ) (G K : Diagram n) : Option (Diagram n) :=
  sharpDiagRecAux ((G.image Prod.snd).sup id + 1) α G K

/-- Column-recursive definition of $\flat_E(K)$ with column-depth fuel `m`. -/
def flatDiagRecAux : ℕ → (Fin n → ℕ) → Diagram n → Diagram n → Option (Diagram n)
  | 0, α, E, K => if (kohnertLabel α K).isSome ∧ E = ∅ then some K else none
  | m + 1, α, E, K =>
    if (kohnertLabel α K).isSome then
      let E_ge2 := shiftDiagramLeft E
      let es := (List.finRange n).reverse.filter fun r ↦ (r, 0) ∈ E
      (flatList α es K).bind fun ⟨Dm, _⟩ ↦
        let L₁' := diagramColSet Dm 0
        (flatDiagRecAux m (peelComp (compMaxBelow α L₁')) E_ge2 (shiftDiagramLeft K)).map fun t' ↦
          consDiagramColZero L₁' t'
    else
      none

/-- Column-recursive description of $\flat_E(K)$. -/
def flatDiagRec (α : Fin n → ℕ) (E K : Diagram n) : Option (Diagram n) :=
  flatDiagRecAux ((E.image Prod.snd).sup id + 1) α E K

private def sharpColsFrom (α : Fin n → ℕ) (G : Diagram n) : ℕ → Diagram n → Option (Diagram n)
  | 0, K => if (kohnertLabel α K).isSome then some K else none
  | m + 1, K =>
    if (kohnertLabel α K).isSome then
      ((colCellsBottomToTop G m).foldlM (fun D p ↦ sharpCellOp α p D) K).bind
        (sharpColsFrom α G m)
    else
      none

private def flatColsUpTo (α : Fin n → ℕ) (E : Diagram n) : ℕ → Diagram n → Option (Diagram n)
  | 0, K => if (kohnertLabel α K).isSome then some K else none
  | m + 1, K =>
    (flatColsUpTo α E m K).bind fun D ↦
      (colCellsTopToBottom E m).foldlM (fun D' p ↦ flatCellOp α p D') D

private lemma sharpColsFrom_eq_sharpDiagOp (α : Fin n → ℕ) (G : Diagram n) :
    ∀ (m : ℕ) (K : Diagram n), (∀ p ∈ G, p.2 < m) →
      sharpColsFrom α G m K = sharpDiagOp α G K := by
  have hbase : ∀ (m : ℕ) (K : Diagram n),
      sharpColsFrom α G m K =
        if (kohnertLabel α K).isSome then
          ((List.range m).reverse.flatMap (colCellsBottomToTop G)).foldlM
            (fun D p ↦ sharpCellOp α p D) K
        else none := by
    intro m
    induction m with
    | zero => intro K; simp [sharpColsFrom]
    | succ m ih =>
      intro K
      simp only [sharpColsFrom, List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.flatMap_cons, List.foldlM_append]
      by_cases hk : (kohnertLabel α K).isSome
      · rw [ite_eq_left hk, ite_eq_left hk]
        cases hcol : (colCellsBottomToTop G m).foldlM (fun D p ↦ sharpCellOp α p D) K with
        | none => simp
        | some D₁ =>
          simp only [Option.bind_some]
          have hk₁ : (kohnertLabel α D₁).isSome := by
            have hstep : ∀ (ps : List (Fin n × ℕ)) (A B : Diagram n),
                (kohnertLabel α A).isSome →
                ps.foldlM (fun D p ↦ sharpCellOp α p D) A = some B →
                (kohnertLabel α B).isSome := by
              intro ps
              induction ps with
              | nil =>
                intro A B hA h
                simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
                subst h; exact hA
              | cons q qs ihq =>
                intro A B hA h
                simp only [List.foldlM_cons] at h
                cases hq : sharpCellOp α q A with
                | none => simp [hq] at h
                | some A' =>
                  rw [hq] at h
                  dsimp only [Bind.bind, Option.bind] at h
                  have hA' : (kohnertLabel α A').isSome := by
                    simp only [sharpCellOp, ite_eq_left hA] at hq
                    split_ifs at hq with hS
                    rcases Option.some.inj hq with rfl
                    exact (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2.2
                  exact ihq A' B hA' h
            exact hstep _ K D₁ hk hcol
          dsimp only [Bind.bind, Option.bind]
          rw [ih D₁, ite_eq_left hk₁]
      · simp [hk]
  intro m K hm
  rw [hbase m K, sharpDiagOp, sharpCellsList]
  have hrange : ∀ (a b : ℕ), (∀ p ∈ G, p.2 < a) → (∀ p ∈ G, p.2 < b) →
      (List.range a).reverse.flatMap (colCellsBottomToTop G) =
        (List.range b).reverse.flatMap (colCellsBottomToTop G) := by
    have hzero : ∀ (a : ℕ), (∀ p ∈ G, p.2 < a) →
        ∀ c : ℕ, a ≤ c → colCellsBottomToTop G c = [] := by
      intro a ha c hle
      simp only [colCellsBottomToTop, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro r _ hrG
      have := ha (r, c) (of_decide_eq_true hrG)
      omega
    have hprefix : ∀ (a d : ℕ), (∀ p ∈ G, p.2 < a) →
        (List.range (a + d)).reverse.flatMap (colCellsBottomToTop G) =
          (List.range a).reverse.flatMap (colCellsBottomToTop G) := by
      intro a d ha
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [Nat.add_succ, List.range_succ, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.flatMap_cons, hzero a ha (a + d) (by omega), List.nil_append,
          ihd]
    intro a b ha hb
    rcases le_total a b with hab | hba
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      exact (hprefix a d ha).symm
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
      exact hprefix b d hb
  rw [hrange m ((G.image Prod.snd).sup id + 1) hm fun p hp ↦ by
    have hle : p.2 ≤ (G.image Prod.snd).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    omega]

private lemma flatColsUpTo_eq_flatDiagOp (α : Fin n → ℕ) (E : Diagram n) :
    ∀ (m : ℕ) (K : Diagram n), (∀ p ∈ E, p.2 < m) →
      flatColsUpTo α E m K = flatDiagOp α E K := by
  have hbase : ∀ (m : ℕ) (K : Diagram n),
      flatColsUpTo α E m K =
        if (kohnertLabel α K).isSome then
          ((List.range m).flatMap (colCellsTopToBottom E)).foldlM
            (fun D p ↦ flatCellOp α p D) K
        else none := by
    intro m
    induction m with
    | zero => intro K; simp [flatColsUpTo]
    | succ m ih =>
      intro K
      simp only [flatColsUpTo, ih K, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.foldlM_append]
      split_ifs <;> rfl
  intro m K hm
  rw [hbase m K, flatDiagOp, flatCellsList]
  have hrange : ∀ (a b : ℕ), (∀ p ∈ E, p.2 < a) → (∀ p ∈ E, p.2 < b) →
      (List.range a).flatMap (colCellsTopToBottom E) =
        (List.range b).flatMap (colCellsTopToBottom E) := by
    have hzero : ∀ (a : ℕ), (∀ p ∈ E, p.2 < a) →
        ∀ c : ℕ, a ≤ c → colCellsTopToBottom E c = [] := by
      intro a ha c hle
      simp only [colCellsTopToBottom, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro r _ hrE
      have := ha (r, c) (of_decide_eq_true hrE)
      omega
    have hprefix : ∀ (a d : ℕ), (∀ p ∈ E, p.2 < a) →
        (List.range (a + d)).flatMap (colCellsTopToBottom E) =
          (List.range a).flatMap (colCellsTopToBottom E) := by
      intro a d ha
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [Nat.add_succ, List.range_succ, List.flatMap_append, List.flatMap_singleton,
          hzero a ha (a + d) (by omega), List.append_nil, ihd]
    intro a b ha hb
    rcases le_total a b with hab | hba
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      exact (hprefix a d ha).symm
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
      exact hprefix b d hb
  rw [hrange m ((E.image Prod.snd).sup id + 1) hm fun p hp ↦ by
    have hle : p.2 ≤ (E.image Prod.snd).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    omega]

private lemma sharpColsFrom_consColZero_succ {α : Fin n → ℕ} {K₁ : Finset (Fin n)}
    (hK : SubsetBruhatLe K₁ (compSupport α)) (G : Diagram n) :
    ∀ (m : ℕ) (d : Diagram n),
      sharpColsFrom α G (m + 1) (consDiagramColZero K₁ d) =
        (sharpColsFrom (peelComp (compMaxBelow α K₁)) (shiftDiagramLeft G) m d).bind fun d' ↦
          (sharpList α ((List.finRange n).filter fun r ↦ (r, 0) ∈ G)
            (consDiagramColZero K₁ d')).map Prod.fst
  | 0, d => by
    have hlbl : (kohnertLabel α (consDiagramColZero K₁ d)).isSome =
        (kohnertLabel (peelComp (compMaxBelow α K₁)) d).isSome := by
      apply Bool.eq_iff_iff.mpr
      rw [isSome_kohnertLabel_iff, isSome_kohnertLabel_iff,
        mem_kohnertDiagrams_consColZero_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hK, h⟩⟩
    simp only [sharpColsFrom, colCellsBottomToTop, hlbl]
    by_cases hk : (kohnertLabel (peelComp (compMaxBelow α K₁)) d).isSome
    · rw [ite_eq_left hk, ite_eq_left hk, Option.bind_some]
      have hk_full : (kohnertLabel α (consDiagramColZero K₁ d)).isSome := hlbl ▸ hk
      rw [← sharpList_foldlM_zero, ite_eq_left hk_full]
      cases hfold : ((List.finRange n).filter (fun r ↦ decide ((r, 0) ∈ G))).map (fun r ↦ (r, 0))
          |>.foldlM (fun D p ↦ sharpCellOp α p D) (consDiagramColZero K₁ d) with
      | none => rfl
      | some D_end =>
        have hk_end : (kohnertLabel α D_end).isSome := by
          have hstep : ∀ (ps : List (Fin n × ℕ)) (A B : Diagram n),
              (kohnertLabel α A).isSome →
              ps.foldlM (fun D p ↦ sharpCellOp α p D) A = some B →
              (kohnertLabel α B).isSome := by
            intro ps
            induction ps with
            | nil =>
              intro A B hA h
              simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
              subst h; exact hA
            | cons q qs ihq =>
              intro A B hA h
              simp only [List.foldlM_cons] at h
              cases hq : sharpCellOp α q A with
              | none => simp [hq] at h
              | some A' =>
                rw [hq] at h
                dsimp only [Bind.bind, Option.bind] at h
                have hA' : (kohnertLabel α A').isSome := by
                  simp only [sharpCellOp, ite_eq_left hA] at hq
                  split_ifs at hq with hS
                  rcases Option.some.inj hq with rfl
                  exact (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2.2
                exact ihq A' B hA' h
          exact hstep _ _ _ hk_full hfold
        simp only [Option.bind_some, ite_eq_left hk_end]
    · simp [hk]
  | m + 1, d => by
    have hlbl : (kohnertLabel α (consDiagramColZero K₁ d)).isSome =
        (kohnertLabel (peelComp (compMaxBelow α K₁)) d).isSome := by
      apply Bool.eq_iff_iff.mpr
      rw [isSome_kohnertLabel_iff, isSome_kohnertLabel_iff,
        mem_kohnertDiagrams_consColZero_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hK, h⟩⟩
    simp only [sharpColsFrom, hlbl, foldlM_colCellsBottomToTop_consColZero_succ hK]
    by_cases hk : (kohnertLabel (peelComp (compMaxBelow α K₁)) d).isSome
    · rw [ite_eq_left hk, ite_eq_left hk]
      cases hcol : (colCellsBottomToTop (shiftDiagramLeft G) m).foldlM
          (fun D p ↦ sharpCellOp (peelComp (compMaxBelow α K₁)) p D) d with
      | none => simp
      | some d₁ =>
        simp only [Option.map_some, Option.bind_some]
        exact sharpColsFrom_consColZero_succ hK G m d₁
    · simp [hk]

private lemma flatColsUpTo_succ_eq (α : Fin n → ℕ) (E : Diagram n) :
    ∀ (m : ℕ) (K : Diagram n),
      flatColsUpTo α E (m + 1) K =
        (flatList α ((List.finRange n).reverse.filter fun r ↦ (r, 0) ∈ E) K).bind fun ⟨Dm, _⟩ ↦
          let L₁' := diagramColSet Dm 0
          (flatColsUpTo (peelComp (compMaxBelow α L₁')) (shiftDiagramLeft E) m
            (shiftDiagramLeft K)).map fun t' ↦ consDiagramColZero L₁' t'
  | 0, K => by
    simp only [flatColsUpTo, colCellsTopToBottom]
    by_cases hk : (kohnertLabel α K).isSome
    · rw [ite_eq_left hk, Option.bind_some]
      have hfl := flatList_foldlM_zero α ((List.finRange n).reverse.filter fun r ↦ (r, 0) ∈ E) K
      rw [ite_eq_left hk] at hfl
      rw [hfl]
      cases hres : flatList α ((List.finRange n).reverse.filter fun r ↦ (r, 0) ∈ E) K with
      | none => simp
      | some p =>
        rcases p with ⟨Dm, gs⟩
        simp only [Option.map_some, Option.bind_some]
        obtain ⟨hDm_kd, hDm_sh⟩ := flatList_mem_and_shiftLeft hres
        rw [mem_kohnertDiagrams_iff_peel] at hDm_kd
        have hk_sh : (kohnertLabel (peelComp (compMaxBelow α (diagramColSet Dm 0)))
            (shiftDiagramLeft K)).isSome := by
          rw [← hDm_sh]
          exact isSome_kohnertLabel_iff.mpr hDm_kd.2
        rw [ite_eq_left hk_sh, Option.map_some, ← hDm_sh,
          consDiagramColZero_diagramColSet_shiftDiagramLeft]
    · rw [ite_eq_right hk]
      have hfl := flatList_foldlM_zero α ((List.finRange n).reverse.filter fun r ↦ (r, 0) ∈ E) K
      rw [ite_eq_right hk] at hfl
      cases hres : flatList α ((List.finRange n).reverse.filter fun r ↦ (r, 0) ∈ E) K with
      | none => rfl
      | some p => rw [hres] at hfl; simp at hfl
  | m + 1, K => by
    conv_lhs => rw [flatColsUpTo]
    rw [flatColsUpTo_succ_eq α E m K]
    cases hres : flatList α ((List.finRange n).reverse.filter fun r ↦ (r, 0) ∈ E) K with
    | none => rfl
    | some p =>
      rcases p with ⟨Dm, gs⟩
      simp only [Option.bind_some]
      obtain ⟨hDm_kd, _⟩ := flatList_mem_and_shiftLeft hres
      rw [mem_kohnertDiagrams_iff_peel] at hDm_kd
      have hL₁' : SubsetBruhatLe (diagramColSet Dm 0) (compSupport α) := hDm_kd.1
      conv_rhs => rw [flatColsUpTo]
      cases hrec : flatColsUpTo (peelComp (compMaxBelow α (diagramColSet Dm 0)))
          (shiftDiagramLeft E) m (shiftDiagramLeft K) with
      | none => rfl
      | some t' =>
        simp only [Option.map_some, Option.bind_some]
        exact foldlM_colCellsTopToBottom_consColZero_succ hL₁' E m t'

private lemma sharpDiagRecAux_eq_sharpColsFrom :
    ∀ (m : ℕ) (α : Fin n → ℕ) (G K : Diagram n), (∀ p ∈ G, p.2 < m) →
      sharpDiagRecAux m α G K = sharpColsFrom α G m K
  | 0, α, G, K, hm => by
    have hG0 : G = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; have := hm p hp; omega
    subst hG0
    simp only [sharpDiagRecAux, sharpColsFrom, and_true]
  | m + 1, α, G, K, hm => by
    simp only [sharpDiagRecAux]
    by_cases hk : (kohnertLabel α K).isSome
    · rw [ite_eq_left hk]
      have hK_kd := isSome_kohnertLabel_iff.mp hk
      rw [mem_kohnertDiagrams_iff_peel] at hK_kd
      have hK₁ : SubsetBruhatLe (diagramColSet K 0) (compSupport α) := hK_kd.1
      have hm_sh : ∀ p ∈ shiftDiagramLeft G, p.2 < m := by
        intro ⟨r, c⟩ hp
        rw [mem_shiftDiagramLeft_iff] at hp
        have := hm (r, c + 1) hp; omega
      rw [sharpDiagRecAux_eq_sharpColsFrom m _ _ _ hm_sh]
      have hK_eq : consDiagramColZero (diagramColSet K 0) (shiftDiagramLeft K) = K :=
        consDiagramColZero_diagramColSet_shiftDiagramLeft K
      conv_rhs => rw [← hK_eq]
      rw [sharpColsFrom_consColZero_succ hK₁ G m (shiftDiagramLeft K)]
    · rw [ite_eq_right hk, sharpColsFrom, ite_eq_right hk]

private lemma flatDiagRecAux_eq_flatColsUpTo :
    ∀ (m : ℕ) (α : Fin n → ℕ) (E K : Diagram n), (∀ p ∈ E, p.2 < m) →
      flatDiagRecAux m α E K = flatColsUpTo α E m K
  | 0, α, E, K, hm => by
    have hE0 : E = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; have := hm p hp; omega
    subst hE0
    simp only [flatDiagRecAux, flatColsUpTo, and_true]
  | m + 1, α, E, K, hm => by
    simp only [flatDiagRecAux, flatColsUpTo_succ_eq]
    by_cases hk : (kohnertLabel α K).isSome
    · rw [ite_eq_left hk]
      cases hres : flatList α ((List.finRange n).reverse.filter fun r ↦ (r, 0) ∈ E) K with
      | none => simp
      | some p =>
        rcases p with ⟨Dm, gs⟩
        simp only [Option.bind_some]
        have hm_sh : ∀ p ∈ shiftDiagramLeft E, p.2 < m := by
          intro ⟨r, c⟩ hp
          rw [mem_shiftDiagramLeft_iff] at hp
          have := hm (r, c + 1) hp; omega
        rw [flatDiagRecAux_eq_flatColsUpTo m _ _ _ hm_sh]
    · rw [ite_eq_right hk]
      have hfl := flatList_foldlM_zero α ((List.finRange n).reverse.filter fun r ↦ (r, 0) ∈ E) K
      rw [ite_eq_right hk] at hfl
      cases hres : flatList α ((List.finRange n).reverse.filter fun r ↦ (r, 0) ∈ E) K with
      | none => simp
      | some p => rw [hres] at hfl; simp at hfl

/-- Equivalence of the column-recursive operator `sharpDiagRec α G K` and the sweep operator
`sharpDiagOp α G K`. -/
theorem sharpDiagRec_eq_sharpDiagOp (α : Fin n → ℕ) (G K : Diagram n) :
    sharpDiagRec α G K = sharpDiagOp α G K := by
  have hm : ∀ p ∈ G, p.2 < (G.image Prod.snd).sup id + 1 := fun p hp ↦ by
    have hle : p.2 ≤ (G.image Prod.snd).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    omega
  rw [sharpDiagRec, sharpDiagRecAux_eq_sharpColsFrom _ α G K hm,
    sharpColsFrom_eq_sharpDiagOp α G _ K hm]

/-- Equivalence of the column-recursive operator `flatDiagRec α E K` and the sweep operator
`flatDiagOp α E K`. -/
theorem flatDiagRec_eq_flatDiagOp (α : Fin n → ℕ) (E K : Diagram n) :
    flatDiagRec α E K = flatDiagOp α E K := by
  have hm : ∀ p ∈ E, p.2 < (E.image Prod.snd).sup id + 1 := fun p hp ↦ by
    have hle : p.2 ≤ (E.image Prod.snd).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    omega
  rw [flatDiagRec, flatDiagRecAux_eq_flatColsUpTo _ α E K hm,
    flatColsUpTo_eq_flatDiagOp α E _ K hm]

/-- Column-recursive definition of $\Psi_\alpha$ with column-depth fuel `m`. -/
def psiRecAux : ℕ → (Fin n → ℕ) → DiagramPair n → Option (DiagramPair n)
  | 0, α, D =>
    if D.kohnert = ∅ ∧ D.ghost = ∅ ∧ (kohnertLabel α ∅).isSome then some D else none
  | m + 1, α, D =>
    if (kohnertLabel α D.kohnert).isSome then
      let K₁ := D.colZeroKohnert
      let G₁ := D.colZeroGhost
      let d := D.shiftLeft
      let γ := peelComp (compMaxBelow α K₁)
      let gs := (List.finRange n).filter (· ∈ G₁)
      (psiRecAux m γ d).bind fun t ↦
        (sharpList α gs (consDiagramColZero K₁ t.kohnert)).bind fun ⟨Dm, ks⟩ ↦
          if hdisj : Disjoint Dm (consDiagramColZero ks.toFinset t.ghost) then
            some ⟨Dm, consDiagramColZero ks.toFinset t.ghost, hdisj⟩
          else
            none
    else
      none

/-- Base equation for `psiRecAux` at fuel `0`. -/
theorem psiRecAux_zero (α : Fin n → ℕ) (D : DiagramPair n) :
    psiRecAux 0 α D =
      if D.kohnert = ∅ ∧ D.ghost = ∅ ∧ (kohnertLabel α ∅).isSome then some D else none := rfl

/-- Step equation for `psiRecAux` at fuel `m + 1`. -/
theorem psiRecAux_succ (m : ℕ) (α : Fin n → ℕ) (D : DiagramPair n) :
    psiRecAux (m + 1) α D =
      if (kohnertLabel α D.kohnert).isSome then
        (psiRecAux m (peelComp (compMaxBelow α D.colZeroKohnert)) D.shiftLeft).bind fun t ↦
          (sharpList α ((List.finRange n).filter (· ∈ D.colZeroGhost))
            (consDiagramColZero D.colZeroKohnert t.kohnert)).bind fun ⟨Dm, ks⟩ ↦
            if hdisj : Disjoint Dm (consDiagramColZero ks.toFinset t.ghost) then
              some ⟨Dm, consDiagramColZero ks.toFinset t.ghost, hdisj⟩
            else
              none
      else
        none := rfl

/-- Column-recursive description of $\Psi_\alpha$. -/
def psiRec (α : Fin n → ℕ) (D : DiagramPair n) : Option (DiagramPair n) :=
  psiRecAux ((D.cells.image Prod.snd).sup id + 1) α D

/-- Column-recursive definition of $\Phi_\alpha$ with column-depth fuel `m`. -/
def phiRecAux : ℕ → (Fin n → ℕ) → DiagramPair n → Option (DiagramPair n)
  | 0, α, T =>
    if T.kohnert = ∅ ∧ T.ghost = ∅ ∧ (kohnertLabel α ∅).isSome then some T else none
  | m + 1, α, T =>
    if (kohnertLabel α T.kohnert).isSome then
      let L₁ := T.colZeroKohnert
      let E₁ := T.colZeroGhost
      let t := T.shiftLeft
      let es := (List.finRange n).reverse.filter (· ∈ E₁)
      (flatList α es (consDiagramColZero L₁ t.kohnert)).bind fun ⟨Dm, gs⟩ ↦
        let L₁' := diagramColSet Dm 0
        let γ := peelComp (compMaxBelow α L₁')
        (phiRecAux m γ t).bind fun d ↦
          if hdisj : Disjoint (consDiagramColZero L₁' d.kohnert)
              (consDiagramColZero gs.toFinset d.ghost) then
            some ⟨consDiagramColZero L₁' d.kohnert,
              consDiagramColZero gs.toFinset d.ghost, hdisj⟩
          else
            none
    else
      none

/-- Base equation for `phiRecAux` at fuel `0`. -/
theorem phiRecAux_zero (α : Fin n → ℕ) (T : DiagramPair n) :
    phiRecAux 0 α T =
      if T.kohnert = ∅ ∧ T.ghost = ∅ ∧ (kohnertLabel α ∅).isSome then some T else none := rfl

/-- Step equation for `phiRecAux` at fuel `m + 1`. -/
theorem phiRecAux_succ (m : ℕ) (α : Fin n → ℕ) (T : DiagramPair n) :
    phiRecAux (m + 1) α T =
      if (kohnertLabel α T.kohnert).isSome then
        (flatList α ((List.finRange n).reverse.filter (· ∈ T.colZeroGhost))
          (consDiagramColZero T.colZeroKohnert T.shiftLeft.kohnert)).bind fun ⟨Dm, gs⟩ ↦
          (phiRecAux m (peelComp (compMaxBelow α (diagramColSet Dm 0))) T.shiftLeft).bind fun d ↦
            if hdisj : Disjoint (consDiagramColZero (diagramColSet Dm 0) d.kohnert)
                (consDiagramColZero gs.toFinset d.ghost) then
              some ⟨consDiagramColZero (diagramColSet Dm 0) d.kohnert,
                consDiagramColZero gs.toFinset d.ghost, hdisj⟩
            else
              none
      else
        none := rfl

/-- Column-recursive description of $\Phi_\alpha$. -/
def phiRec (α : Fin n → ℕ) (T : DiagramPair n) : Option (DiagramPair n) :=
  phiRecAux ((T.cells.image Prod.snd).sup id + 1) α T

/-- Equivalence of `psiRecAux m α D` and `psiMapOpt α D` whenever all cells of `D` lie in columns
`< m`. -/
theorem psiRecAux_eq_psiMapOpt :
    ∀ (m : ℕ) (α : Fin n → ℕ) (D : DiagramPair n), (∀ p ∈ D.cells, p.2 < m) →
      psiRecAux m α D = psiMapOpt α D
  | 0, α, D, hm => by
    have hK0 : D.kohnert = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; have := hm p (D.kohnert_subset_cells hp); omega
    have hG0 : D.ghost = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; have := hm p (D.ghost_subset_cells hp); omega
    have hcells_nil : sharpCellsList (∅ : Diagram n) = [] := by
      simp [sharpCellsList, colCellsBottomToTop]
    simp only [psiRecAux, psiMapOpt, hK0, hG0, true_and, sharpDiagOp, hcells_nil, List.foldlM_nil,
      Option.pure_def]
    by_cases hk : (kohnertLabel α ∅).isSome
    · rw [ite_eq_left hk, ite_eq_left hk, Option.map_some]
      congr 1
      refine DiagramPair.ext hK0 ?_
      ext ⟨r, c⟩; simp [DiagramPair.cells_def, hK0, hG0]
    · simp [hk]
  | m + 1, α, D, hm => by
    simp only [psiRecAux, psiMapOpt]
    by_cases hk : (kohnertLabel α D.kohnert).isSome
    · rw [ite_eq_left hk]
      have hK_kd := isSome_kohnertLabel_iff.mp hk
      rw [mem_kohnertDiagrams_iff_peel] at hK_kd
      have hK₁ : SubsetBruhatLe D.colZeroKohnert (compSupport α) := hK_kd.1
      have hm_d : ∀ p ∈ D.shiftLeft.cells, p.2 < m := by
        intro ⟨r, c⟩ hp
        rw [cells_shiftLeft, mem_shiftDiagramLeft_iff] at hp
        have := hm (r, c + 1) hp; omega
      rw [psiRecAux_eq_psiMapOpt m _ D.shiftLeft hm_d, psiMapOpt]
      have hm_G : ∀ p ∈ D.ghost, p.2 < m + 1 := fun p hp ↦ hm p (D.ghost_subset_cells hp)
      have hm_dG : ∀ p ∈ D.shiftLeft.ghost, p.2 < m := fun p hp ↦
        hm_d p (D.shiftLeft.ghost_subset_cells hp)
      have hsharp : sharpDiagOp α D.ghost D.kohnert =
          (sharpDiagOp (peelComp (compMaxBelow α D.colZeroKohnert)) D.shiftLeft.ghost
            D.shiftLeft.kohnert).bind fun t_k ↦
            (sharpList α ((List.finRange n).filter (· ∈ D.colZeroGhost))
              (consDiagramColZero D.colZeroKohnert t_k)).map Prod.fst := by
        rw [← sharpColsFrom_eq_sharpDiagOp α D.ghost (m + 1) D.kohnert hm_G,
          ← sharpColsFrom_eq_sharpDiagOp _ D.shiftLeft.ghost m D.shiftLeft.kohnert hm_dG]
        have hK_eq : consDiagramColZero D.colZeroKohnert D.shiftLeft.kohnert = D.kohnert :=
          consDiagramColZero_diagramColSet_shiftDiagramLeft D.kohnert
        conv_lhs => rw [← hK_eq]
        rw [sharpColsFrom_consColZero_succ hK₁ D.ghost m D.shiftLeft.kohnert]
        have hfilt_eq : ((List.finRange n).filter fun r ↦ (r, 0) ∈ D.ghost) =
            (List.finRange n).filter (· ∈ D.colZeroGhost) := by
          congr 1; ext r; exact decide_eq_decide.mpr mem_colZeroGhost_iff.symm
        rw [hfilt_eq]
        rfl
      rw [hsharp]
      cases hrec : sharpDiagOp (peelComp (compMaxBelow α D.colZeroKohnert)) D.shiftLeft.ghost
          D.shiftLeft.kohnert with
      | none => simp
      | some t_k =>
        simp only [Option.map_some, Option.bind_some]
        cases hlist : sharpList α ((List.finRange n).filter (· ∈ D.colZeroGhost))
            (consDiagramColZero D.colZeroKohnert t_k) with
        | none => simp
        | some p =>
          rcases p with ⟨Dm, ks⟩
          simp only [Option.map_some, Option.bind_some]
          have hpw_fin : (List.finRange n).Pairwise (· < ·) := by
            rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij]
          have hpw : ((List.finRange n).filter (· ∈ D.colZeroGhost)).Pairwise (· < ·) :=
            List.Pairwise.filter _ hpw_fin
          have hdisj_gs : ∀ g ∈ (List.finRange n).filter (· ∈ D.colZeroGhost),
              g ∉ diagramColSet (consDiagramColZero D.colZeroKohnert t_k) 0 := by
            intro g hg
            simp only [List.mem_filter, List.mem_finRange, true_and,
              diagramColSet_consDiagramColZero_zero] at hg ⊢
            exact Finset.disjoint_left.mp D.disjoint_colZero.symm (of_decide_eq_true hg)
          obtain ⟨_, _, _, hks_not, hks_union, hDm_sh⟩ :=
            sharpList_colZero_properties hpw hdisj_gs hlist
          rw [diagramColSet_consDiagramColZero_zero] at hks_union
          rw [shiftDiagramLeft_consDiagramColZero] at hDm_sh
          have hgs_eq : ((List.finRange n).filter (· ∈ D.colZeroGhost)).toFinset =
              D.colZeroGhost := by
            ext r; simp
          rw [hgs_eq] at hks_union
          have hghost_eq : consDiagramColZero ks.toFinset (D.shiftLeft.cells \ t_k) =
              D.cells \ Dm := by
            ext ⟨r, c⟩
            cases c with
            | zero =>
              simp only [mem_consDiagramColZero_zero, List.mem_toFinset, Finset.mem_sdiff,
                DiagramPair.mem_cells_iff, ← mem_colZeroKohnert_iff, ← mem_colZeroGhost_iff]
              constructor
              · intro hrk
                have hmem : r ∈ D.colZeroKohnert ∪ D.colZeroGhost :=
                  hks_union ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hrk)
                exact ⟨(Finset.mem_union.mp hmem).imp id id,
                  fun hDm0 ↦ hks_not r hrk (mem_diagramColSet_iff.mpr hDm0)⟩
              · rintro ⟨hmem, hnot⟩
                have hun : r ∈ diagramColSet Dm 0 ∪ ks.toFinset :=
                  hks_union.symm ▸ Finset.mem_union.mpr hmem
                rcases Finset.mem_union.mp hun with hDm0 | hrk
                · exact absurd (mem_diagramColSet_iff.mp hDm0) hnot
                · exact List.mem_toFinset.mp hrk
            | succ c =>
              simp only [mem_consDiagramColZero_succ, Finset.mem_sdiff, cells_shiftLeft,
                mem_shiftDiagramLeft_iff, ← hDm_sh]
          have hdisj_ok :
              Disjoint Dm (consDiagramColZero ks.toFinset (D.shiftLeft.cells \ t_k)) := by
            rw [hghost_eq]; exact Finset.disjoint_sdiff
          rw [dite_eq_left hdisj_ok]
          congr 1
          exact DiagramPair.ext rfl hghost_eq
    · rw [ite_eq_right hk, sharpDiagOp, ite_eq_right hk, Option.map_none]

/-- Equivalence of `psiRec α D` and `psiMapOpt α D` for every `D : DiagramPair n`. -/
theorem psiRec_eq_psiMapOpt (α : Fin n → ℕ) (D : DiagramPair n) :
    psiRec α D = psiMapOpt α D :=
  psiRecAux_eq_psiMapOpt _ α D fun p hp ↦ by
    have hle : p.2 ≤ (D.cells.image Prod.snd).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    omega

/-- Equivalence of `phiRecAux m α T` and `phiMapOpt α T` whenever all cells of `T` lie in columns
`< m`. -/
theorem phiRecAux_eq_phiMapOpt :
    ∀ (m : ℕ) (α : Fin n → ℕ) (T : DiagramPair n), (∀ p ∈ T.cells, p.2 < m) →
      phiRecAux m α T = phiMapOpt α T
  | 0, α, T, hm => by
    have hK0 : T.kohnert = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; have := hm p (T.kohnert_subset_cells hp); omega
    have hG0 : T.ghost = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; have := hm p (T.ghost_subset_cells hp); omega
    have hcells_nil : flatCellsList (∅ : Diagram n) = [] := by
      simp [flatCellsList, colCellsTopToBottom]
    simp only [phiRecAux, phiMapOpt, hK0, hG0, true_and, flatDiagOp, hcells_nil, List.foldlM_nil,
      Option.pure_def]
    by_cases hk : (kohnertLabel α ∅).isSome
    · rw [ite_eq_left hk, ite_eq_left hk, Option.map_some]
      congr 1
      refine DiagramPair.ext hK0 ?_
      ext ⟨r, c⟩; simp [DiagramPair.cells_def, hK0, hG0]
    · simp [hk]
  | m + 1, α, T, hm => by
    simp only [phiRecAux, phiMapOpt]
    by_cases hk : (kohnertLabel α T.kohnert).isSome
    · rw [ite_eq_left hk]
      have hK_eq : consDiagramColZero T.colZeroKohnert T.shiftLeft.kohnert = T.kohnert :=
        consDiagramColZero_diagramColSet_shiftDiagramLeft T.kohnert
      rw [hK_eq]
      have hm_t : ∀ p ∈ T.shiftLeft.cells, p.2 < m := by
        intro ⟨r, c⟩ hp
        rw [cells_shiftLeft, mem_shiftDiagramLeft_iff] at hp
        have := hm (r, c + 1) hp; omega
      have hm_E : ∀ p ∈ T.ghost, p.2 < m + 1 := fun p hp ↦ hm p (T.ghost_subset_cells hp)
      have hm_tE : ∀ p ∈ T.shiftLeft.ghost, p.2 < m := fun p hp ↦
        hm_t p (T.shiftLeft.ghost_subset_cells hp)
      set es := (List.finRange n).reverse.filter (· ∈ T.colZeroGhost)
      have hfilt_eq : ((List.finRange n).reverse.filter fun r ↦ (r, 0) ∈ T.ghost) = es := by
        dsimp only [es]; congr 1; ext r; exact decide_eq_decide.mpr mem_colZeroGhost_iff.symm
      have hflat : flatDiagOp α T.ghost T.kohnert =
          (flatList α es T.kohnert).bind fun ⟨Dm, _⟩ ↦
            let L₁' := diagramColSet Dm 0
            (flatDiagOp (peelComp (compMaxBelow α L₁')) T.shiftLeft.ghost
              T.shiftLeft.kohnert).map fun d_k ↦ consDiagramColZero L₁' d_k := by
        rw [← flatColsUpTo_eq_flatDiagOp α T.ghost (m + 1) T.kohnert hm_E,
          flatColsUpTo_succ_eq α T.ghost m T.kohnert, hfilt_eq]
        cases hres : flatList α es T.kohnert with
        | none => simp
        | some p =>
          rcases p with ⟨Dm, gs⟩
          simp only [Option.bind_some]
          congr 2
          exact flatColsUpTo_eq_flatDiagOp _ T.shiftLeft.ghost m T.shiftLeft.kohnert hm_tE
      rw [hflat]
      cases hlist : flatList α es T.kohnert with
      | none => simp
      | some p =>
        rcases p with ⟨Dm, gs⟩
        simp only [Option.bind_some, phiRecAux_eq_phiMapOpt m _ T.shiftLeft hm_t, phiMapOpt]
        cases hrec : flatDiagOp (peelComp (compMaxBelow α (diagramColSet Dm 0)))
            T.shiftLeft.ghost T.shiftLeft.kohnert with
        | none => simp
        | some d_k =>
          simp only [Option.map_some, Option.bind_some]
          have hpw_fin : (List.finRange n).Pairwise (· < ·) := by
            rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij]
          have hpw : es.Pairwise (· > ·) :=
            List.Pairwise.filter _ (List.pairwise_reverse.mpr hpw_fin)
          have hdisj_es : ∀ e ∈ es, e ∉ diagramColSet T.kohnert 0 := by
            intro e he
            simp only [es, List.mem_filter, List.mem_reverse, List.mem_finRange, true_and] at he
            exact Finset.disjoint_left.mp T.disjoint_colZero.symm (of_decide_eq_true he)
          obtain ⟨_, _, _, hgs_not, hgs_union, _⟩ :=
            flatList_colZero_properties hpw hdisj_es hlist
          have hes_eq : es.toFinset = T.colZeroGhost := by
            ext r; simp [es]
          rw [hes_eq] at hgs_union
          have hghost_eq : consDiagramColZero gs.toFinset (T.shiftLeft.cells \ d_k) =
              T.cells \ consDiagramColZero (diagramColSet Dm 0) d_k := by
            ext ⟨r, c⟩
            cases c with
            | zero =>
              simp only [mem_consDiagramColZero_zero, List.mem_toFinset, Finset.mem_sdiff,
                DiagramPair.mem_cells_iff, ← mem_colZeroKohnert_iff, ← mem_colZeroGhost_iff]
              constructor
              · intro hrg
                have hmem : r ∈ T.colZeroKohnert ∪ T.colZeroGhost :=
                  hgs_union ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hrg)
                exact ⟨(Finset.mem_union.mp hmem).imp id id,
                  fun hDm0 ↦ hgs_not r hrg hDm0⟩
              · rintro ⟨hmem, hnot⟩
                have hun : r ∈ diagramColSet Dm 0 ∪ gs.toFinset :=
                  hgs_union.symm ▸ Finset.mem_union.mpr hmem
                rcases Finset.mem_union.mp hun with hDm0 | hrg
                · exact absurd hDm0 hnot
                · exact List.mem_toFinset.mp hrg
            | succ c =>
              simp only [mem_consDiagramColZero_succ, Finset.mem_sdiff, cells_shiftLeft,
                mem_shiftDiagramLeft_iff]
          have hdisj_ok : Disjoint (consDiagramColZero (diagramColSet Dm 0) d_k)
              (consDiagramColZero gs.toFinset (T.shiftLeft.cells \ d_k)) := by
            rw [hghost_eq]; exact Finset.disjoint_sdiff
          rw [dite_eq_left hdisj_ok]
          congr 1
          exact DiagramPair.ext rfl hghost_eq
    · rw [ite_eq_right hk, flatDiagOp, ite_eq_right hk, Option.map_none]

/-- Equivalence of `phiRec α T` and `phiMapOpt α T` for every `T : DiagramPair n`. -/
theorem phiRec_eq_phiMapOpt (α : Fin n → ℕ) (T : DiagramPair n) :
    phiRec α T = phiMapOpt α T :=
  phiRecAux_eq_phiMapOpt _ α T fun p hp ↦ by
    have hle : p.2 ≤ (T.cells.image Prod.snd).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    omega

end RecursiveMaps

end Papers.arxiv_2206_08993
