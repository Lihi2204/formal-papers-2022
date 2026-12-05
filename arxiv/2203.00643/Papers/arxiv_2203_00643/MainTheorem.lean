module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Brendan Mallery, Adélie Garin, and Justin Curry, "A Lattice-Theoretic Perspective on the
Persistence Map", arXiv:2203.00643 (2022-03-01), https://arxiv.org/abs/2203.00643. Original
paper copyright (c) 2022 Brendan Mallery, Adélie Garin, Justin Curry, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2203_00643.ElderMap
public import Papers.arxiv_2203_00643.PosetIsos

/-!
# Natural Isomorphism of the Persistence Map and Lattice Lift

This module completes the formalization of Mallery, Garin, and Curry (`arXiv:2203.00643v1`),
combining the order isomorphisms $\mathcal{PCT}_n \simeq_o \tilde{\mathcal{P}}_n$
(`partialMergeTreeOrderIso`) and $\mathcal{PCB}_n \simeq_o \tilde{\Pi}_n$
(`partialBarcodeOrderIso`) with the Elder-Rule monotone map $H : \mathcal{P}_n \to \Pi_n$
(`elderSubsetMap`) and its unique path lift
$\tilde{H} : \tilde{\mathcal{P}}_n \to \tilde{\Pi}_n$ (`liftElderSubsetMap`) to establish:

1. **Main Theorem**:
   - The commuting natural-isomorphism square
     `liftElderSubsetMap n (partialMergeTreeOrderIso n H) =`
     `partialBarcodeOrderIso n (persistenceMap n H)`
     (`liftElderSubsetMap_comp_partialMergeTreeOrderIso`), expressing `persistenceMap n` and
     `liftElderSubsetMap n` as conjugates along the poset isomorphisms
     (`persistenceMap_eq_conj_liftElderSubsetMap`, `liftElderSubsetMap_eq_conj_persistenceMap`).
   - Surjectivity of `liftElderSubsetMap n`, `persistenceMap n`, and `CombMergeTree.persistence`
     (`liftElderSubsetMap_surjective`, `persistenceMap_surjective`,
     `combMergeTree_persistence_surjective`).
   - Compatibility on maximal chains / flags identifying full combinatorial merge trees and
     combinatorial barcodes (`combBarcodeEquivMaxBotPath_persistence`,
     `combBarcodeEquivFlag_persistence`).
   - Recovery of individual barcode pairs from successive differences in the birth-set filtration
     (`CombBarcode.sdiff_birthSet_partialStage`).
2. **Concrete non-degenerate witnesses on $n = 2$**:
   - `canonicalTreeTwo`, `altTreeTwo`, and `swapTreeTwo` in `CombMergeTree 2`, proving
     `altTreeTwo ≠ swapTreeTwo` while `altTreeTwo.persistence = swapTreeTwo.persistence` (a
     nontrivial persistence-map fiber of size at least $2$).
3. **Compiling counterexamples for Section 2 statement discrepancies**:
   - Failure of literal order-convex chains in `SubsetLattice 2` to reach `⊤`
     (`not_exists_ordConnected_chain_top_subsetLattice_two`).
   - Non-uniqueness of monotone lifts for a bounded lattice homomorphism
     `SubsetLattice 1 →o SubsetLattice 2` violating cover-or-collapse
     (`exists_ne_monotone_lift_subsetLattice_one_two`).

## Main declarations

- `liftElderSubsetMap_comp_partialMergeTreeOrderIso`,
  `persistenceMap_eq_conj_liftElderSubsetMap`,
  `liftElderSubsetMap_eq_conj_persistenceMap`,
  `liftElderSubsetMap_surjective`, `persistenceMap_surjective`,
  `combBarcodeEquivMaxBotPath_persistence`, `combBarcodeEquivFlag_persistence`,
  `combMergeTree_persistence_surjective`, `CombBarcode.sdiff_birthSet_partialStage`.
- `posOneTwo`, `posTwoTwo`, `canonicalParentTwo`, `altParentTwo`, `swapParentTwo`,
  `canonicalTreeTwo`, `altTreeTwo`, `swapTreeTwo`, `canonicalTreeTwo_persistence`,
  `altTreeTwo_ne_swapTreeTwo`, `altTreeTwo_persistence_eq_swapTreeTwo`.
- `not_exists_ordConnected_chain_top_subsetLattice_two`,
  `exists_ne_monotone_lift_subsetLattice_one_two`.

## Source correspondence

- `arXiv:2203.00643v1` (`socg_arXiv_submission.tex`), Section 2, Theorem 3 and its proof (lines
  188–205), together with Section 2 based-path
  and lift definitions (lines 138–139).

## Formalization Notes

- Two minor statement discrepancies in Section 2 (lines 138–139) are documented in
  `README.md#formalization-notes` and witnessed by
  `not_exists_ordConnected_chain_top_subsetLattice_two` and
  `exists_ne_monotone_lift_subsetLattice_one_two`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2203_00643

/-! ### 1. Main Theorem: commuting square and natural isomorphism -/

section TheoremLattice

private noncomputable def liftConjAux (n : ℕ) :
    Order.BotPath (PartitionLattice n) →o Order.BotPath (SubsetLattice n) where
  toFun γ := partialBarcodeOrderIso n (persistenceMap n ((partialMergeTreeOrderIso n).symm γ))
  monotone' _ _ h := (partialBarcodeOrderIso n).map_rel_iff.mpr
    ((persistenceMap n).monotone ((partialMergeTreeOrderIso n).symm.map_rel_iff.mpr h))

private lemma liftConjAux_apply (n : ℕ) (γ : Order.BotPath (PartitionLattice n)) :
    liftConjAux n γ =
      partialBarcodeOrderIso n (persistenceMap n ((partialMergeTreeOrderIso n).symm γ)) := rfl

/-- **Main Theorem**: Under the canonical order isomorphisms
$\mathcal{PCT}_n \simeq_o \tilde{\mathcal{P}}_n$ (`partialMergeTreeOrderIso n`) and
$\mathcal{PCB}_n \simeq_o \tilde{\Pi}_n$ (`partialBarcodeOrderIso n`), the canonical lift
$\tilde{H} : \tilde{\mathcal{P}}_n \to \tilde{\Pi}_n$ (`liftElderSubsetMap n`) of the Elder-Rule
map $H : \mathcal{P}_n \to \Pi_n$ commutes strictly with the persistence map
`persistenceMap n : PartialMergeTree n →o PartialBarcode n`. -/
theorem liftElderSubsetMap_comp_partialMergeTreeOrderIso (n : ℕ) (H : PartialMergeTree n) :
    liftElderSubsetMap n (partialMergeTreeOrderIso n H) =
      partialBarcodeOrderIso n (persistenceMap n H) := by
  have hend : ∀ γ : Order.BotPath (PartitionLattice n),
      (liftConjAux n γ).endpoint = elderSubsetMap n γ.endpoint := fun γ ↦ by
    rw [liftConjAux_apply, endpoint_partialBarcodeOrderIso, birthSet_persistenceMap,
      ← endpoint_partialMergeTreeOrderIso, OrderIso.apply_symm_apply]
  have huniq := eq_liftElderSubsetMap_of_endpoint_eq (liftConjAux n) hend
  have hH := DFunLike.congr_fun huniq (partialMergeTreeOrderIso n H)
  rw [liftConjAux_apply, OrderIso.symm_apply_apply] at hH
  exact hH.symm

/-- Conjugate presentation of `persistenceMap n` via `liftElderSubsetMap n` and the poset order
isomorphisms `partialMergeTreeOrderIso n` and `partialBarcodeOrderIso n`. -/
theorem persistenceMap_eq_conj_liftElderSubsetMap (n : ℕ) (H : PartialMergeTree n) :
    persistenceMap n H =
      (partialBarcodeOrderIso n).symm (liftElderSubsetMap n (partialMergeTreeOrderIso n H)) := by
  rw [liftElderSubsetMap_comp_partialMergeTreeOrderIso, OrderIso.symm_apply_apply]

/-- Conjugate presentation of `liftElderSubsetMap n` via `persistenceMap n` and the poset order
isomorphisms `partialMergeTreeOrderIso n` and `partialBarcodeOrderIso n`. -/
theorem liftElderSubsetMap_eq_conj_persistenceMap (n : ℕ)
    (γ : Order.BotPath (PartitionLattice n)) :
    liftElderSubsetMap n γ =
      partialBarcodeOrderIso n (persistenceMap n ((partialMergeTreeOrderIso n).symm γ)) := by
  rw [← liftElderSubsetMap_comp_partialMergeTreeOrderIso, OrderIso.apply_symm_apply]

private lemma finset_covBy_iff_exists_insert {α : Type*} [DecidableEq α] {A B : Finset α} :
    A ⋖ B ↔ ∃ x ∉ A, B = insert x A := by
  constructor
  · intro hcov
    obtain ⟨x, hxB, hxA⟩ := Finset.exists_of_ssubset hcov.lt
    refine ⟨x, hxA, ((hcov.eq_or_eq (ssubset_insert hxA).le
      (insert_subset hxB hcov.le)).resolve_left (ssubset_insert hxA).ne.symm).symm⟩
  · rintro ⟨x, hxA, rfl⟩
    refine ⟨ssubset_insert hxA, fun C hAC hCB ↦ ?_⟩
    have hc₁ := card_lt_card hAC
    have hc₂ := card_lt_card hCB
    rw [card_insert_of_notMem hxA] at hc₂
    omega

/-- Surjectivity of the lifted Elder-Rule map $\tilde{H} : \tilde{\mathcal{P}}_n \to \tilde{\Pi}_n$.
-/
theorem liftElderSubsetMap_surjective (n : ℕ) : Function.Surjective (liftElderSubsetMap n) := by
  intro δ
  induction δ using Order.BasedPath.induction with
  | bot => exact ⟨⊥, liftElderSubsetMap_bot n⟩
  | extend δ B hcov ih =>
      obtain ⟨γ, rfl⟩ := ih
      have hB_cov : elderSubsetMap n γ.endpoint ⋖ B := by
        rwa [endpoint_liftElderSubsetMap] at hcov
      obtain ⟨i, hi_not, rfl⟩ := finset_covBy_iff_exists_insert.mp hB_cov
      let U := γ.endpoint
      let i' : Fin (n + 1) := ⟨i.1, Nat.lt_succ_of_le i.val_le⟩
      let B₀ : Finset (Fin (n + 1)) := U.part 0
      let Bi : Finset (Fin (n + 1)) := U.part i'
      have hB₀ : B₀ ∈ U.parts := U.part_mem.mpr (mem_univ _)
      have hBi : Bi ∈ U.parts := U.part_mem.mpr (mem_univ _)
      have hBi_min : Bi.min' (U.nonempty_of_mem_parts hBi) = i' := by
        refine le_antisymm (min'_le Bi i' (U.mem_part (mem_univ i'))) ?_
        by_contra hlt
        push Not at hlt
        have hi_mem : i ∈ elderSubsetMap n U :=
          (mem_elderSubsetMap_iff (n := n) (U := U) (i := i)).mpr
            ⟨Bi.min' (U.nonempty_of_mem_parts hBi), min'_mem Bi _, hlt⟩
        exact hi_not hi_mem
      have hB₀_ne_Bi : B₀ ≠ Bi := by
        intro heq
        have h0_mem : (0 : Fin (n + 1)) ∈ Bi := heq ▸ U.mem_part (mem_univ 0)
        have hle := min'_le Bi 0 h0_mem
        rw [hBi_min] at hle
        have hi1 : 1 ≤ i.1 := i.one_le
        have hi0 : i.1 ≤ 0 := Fin.le_def.mp hle
        omega
      let V : PartitionLattice n := U.mergeParts hB₀ hBi
      have hUV : U ⋖ V := Finpartition.covBy_of_mergeParts U hB₀ hBi hB₀_ne_Bi
      have hB₀_min : B₀.min' (U.nonempty_of_mem_parts hB₀) = 0 :=
        le_antisymm (min'_le B₀ 0 (U.mem_part (mem_univ 0))) (Fin.zero_le _)
      have hmax : FinPos.mkPos
          (max (B₀.min' (U.nonempty_of_mem_parts hB₀)) (Bi.min' (U.nonempty_of_mem_parts hBi))).1
          (one_le_val_max_min' hB₀ hBi hB₀_ne_Bi) (val_max_min'_le hB₀ hBi) = i := by
        apply Subtype.ext
        rw [FinPos.val_mkPos, hB₀_min, hBi_min, max_eq_right (Fin.zero_le _)]
      refine ⟨γ.extend V hUV, ?_⟩
      apply Order.BasedPath.ext
      intro X
      rw [mem_liftElderSubsetMap_iff, Order.BasedPath.mem_extend]
      constructor
      · rintro ⟨W, hW, rfl⟩
        rw [Order.BasedPath.mem_extend] at hW
        rcases hW with hW_eq | hWγ
        · left
          rw [hW_eq]
          change elderSubsetMap n V = insert i (elderSubsetMap n U)
          rw [elderSubsetMap_mergeParts U hB₀ hBi hB₀_ne_Bi, hmax]
        · exact Or.inr ((mem_liftElderSubsetMap_iff).mpr ⟨W, hWγ, rfl⟩)
      · rintro (hX_eq | hX)
        · refine ⟨V, Order.BasedPath.mem_extend.mpr (Or.inl rfl), hX_eq ▸ ?_⟩
          change elderSubsetMap n V = insert i (elderSubsetMap n U)
          rw [elderSubsetMap_mergeParts U hB₀ hBi hB₀_ne_Bi, hmax]
        · obtain ⟨W, hWγ, rfl⟩ := (mem_liftElderSubsetMap_iff).mp hX
          exact ⟨W, Order.BasedPath.mem_extend.mpr (Or.inr hWγ), rfl⟩

/-- Surjectivity of the combinatorial persistence map `persistenceMap n : PCT_n →o PCB_n`. -/
theorem persistenceMap_surjective (n : ℕ) : Function.Surjective (persistenceMap n) := by
  intro B
  obtain ⟨γ, hγ⟩ := liftElderSubsetMap_surjective n (partialBarcodeOrderIso n B)
  refine ⟨(partialMergeTreeOrderIso n).symm γ, ?_⟩
  apply (partialBarcodeOrderIso n).injective
  rw [← liftElderSubsetMap_comp_partialMergeTreeOrderIso, OrderIso.apply_symm_apply, hγ]

/-- Compatibility on maximal based paths: the maximal path in $\Pi_n$ of `T.persistence` equals
the $\tilde{H}$-image of the maximal path in $\mathcal{P}_n$ of `T`. -/
theorem combBarcodeEquivMaxBotPath_persistence (n : ℕ) (T : CombMergeTree n) :
    (combBarcodeEquivMaxBotPath n T.persistence : Order.BotPath (SubsetLattice n)) =
      liftElderSubsetMap n (combMergeTreeEquivMaxBotPath n T) := by
  change (T.persistence.partialStage n).toBotPath =
    liftElderSubsetMap n T.toPartialMergeTree.toBotPath
  rw [T.partialStage_persistence le_rfl]
  exact (liftElderSubsetMap_comp_partialMergeTreeOrderIso n T.toPartialMergeTree).symm

/-- Compatibility on maximal flags: the maximal flag in $\Pi_n$ of `T.persistence` equals the
flag associated to the $\tilde{H}$-image of the maximal path of `T`. -/
theorem combBarcodeEquivFlag_persistence (n : ℕ) (T : CombMergeTree n) :
    combBarcodeEquivFlag n T.persistence =
      Order.BasedPath.maxBotPathEquivFlag
        ⟨liftElderSubsetMap n (combMergeTreeEquivMaxBotPath n T),
          combBarcodeEquivMaxBotPath_persistence n T ▸
            (combBarcodeEquivMaxBotPath n T.persistence).2⟩ := by
  rw [combBarcodeEquivFlag_def, Equiv.trans_apply]
  congr 1
  exact Subtype.ext (combBarcodeEquivMaxBotPath_persistence n T)

/-- Every full combinatorial barcode $\sigma \in S_n$ is realized as `T.persistence` for at
least one combinatorial merge tree `T : CombMergeTree n`. -/
theorem combMergeTree_persistence_surjective (n : ℕ) :
    Function.Surjective (CombMergeTree.persistence (n := n)) := by
  intro σ
  obtain ⟨H, hH⟩ := persistenceMap_surjective n (σ.partialStage n)
  have hnum_σ : (σ.partialStage n).numBars = n := by
    rw [← PartialBarcode.card_birthSet, σ.birthSet_partialStage_self, top_eq_univ, card_univ,
      FinPos.card_eq]
  have hlev : H.stageLevel = n := by
    have hc := congrArg PartialBarcode.numBars hH
    rw [numBars_persistenceMap, hnum_σ] at hc
    exact hc
  obtain ⟨T, hsub⟩ := H.exists_tree_eq_stage
  rw [hlev] at hsub
  have hHT : (⟨T.stage n, ⟨T, n, le_rfl, rfl⟩⟩ : PartialMergeTree n) = H :=
    PartialMergeTree.ext hsub.symm
  refine ⟨T, ?_⟩
  have hstage : T.persistence.partialStage n = σ.partialStage n := by
    rw [T.partialStage_persistence le_rfl, hHT, hH]
  apply Equiv.ext
  intro i
  have hm : (i, T.persistence i) ∈ (σ.partialStage n).bars := by
    rw [← hstage, CombBarcode.mem_bars_partialStage_iff]
    exact ⟨rfl, (T.persistence i).val_le⟩
  exact (CombBarcode.mem_bars_partialStage_iff.mp hm).1.symm

/-- Successive-difference recovery: in the birth-set filtration $A_0 \subset A_1 \subset \cdots
\subset A_n$ of a combinatorial barcode $\sigma$, the difference $A_{k+1} \setminus A_k$ consists
precisely of the birth label $\sigma^{-1}(k + 1)$ dying at time $k + 1$. -/
theorem CombBarcode.sdiff_birthSet_partialStage {n : ℕ} (σ : CombBarcode n) {k : ℕ} (hk : k < n) :
    (σ.partialStage (k + 1)).birthSet \ (σ.partialStage k).birthSet =
      {σ.symm (FinPos.mkPos (k + 1) (Nat.le_add_left 1 k) hk)} := by
  let jstar : FinPos n := FinPos.mkPos (k + 1) (Nat.le_add_left 1 k) hk
  ext i
  simp only [mem_sdiff, PartialBarcode.mem_birthSet_iff, CombBarcode.mem_bars_partialStage_iff,
    mem_singleton]
  constructor
  · rintro ⟨⟨j, hσ, hj_le⟩, hnot⟩
    have hj_eq : j = jstar := by
      apply Subtype.ext
      by_contra hne
      have hne' : j.1 ≠ k + 1 := hne
      exact hnot ⟨j, hσ, by change j.1 ≤ k + 1 at hj_le; omega⟩
    subst hj_eq
    exact (σ.symm_apply_eq.mpr hσ.symm).symm
  · rintro rfl
    refine ⟨⟨jstar, σ.apply_symm_apply jstar, le_rfl⟩, ?_⟩
    rintro ⟨j, hσ, hj_le⟩
    have hj_eq : j = jstar := hσ.symm.trans (σ.apply_symm_apply jstar)
    subst hj_eq
    change (k + 1 : ℕ) ≤ k at hj_le
    omega

end TheoremLattice

/-! ### 2. Concrete non-degenerate witnesses and nontrivial persistence fiber on $n = 2$ -/

section ConcreteTwoLeaves

/-- The first internal-node / bar index $1 \in [2]$. -/
abbrev posOneTwo : FinPos 2 := FinPos.mkPos 1 (by omega) (by omega)

/-- The second internal-node / bar index $2 \in [2]$. -/
abbrev posTwoTwo : FinPos 2 := FinPos.mkPos 2 (by omega) (by omega)

/-- Parent map on `MergeVertex 2` merging $\{0, 1\}$ at height $1$ and $\{0, 1, 2\}$ at height $2$.
-/
def canonicalParentTwo (u : MergeVertex 2) (_ : u ≠ rootVertex 2) : FinPos 2 :=
  match u with
  | .inl 0 => posOneTwo
  | .inl 1 => posOneTwo
  | .inl 2 => posTwoTwo
  | .inr _ => posTwoTwo

/-- Parent map on `MergeVertex 2` merging $\{1, 2\}$ at height $1$ and $\{0, 1, 2\}$ at height $2$.
-/
def altParentTwo (u : MergeVertex 2) (_ : u ≠ rootVertex 2) : FinPos 2 :=
  match u with
  | .inl 0 => posTwoTwo
  | .inl 1 => posOneTwo
  | .inl 2 => posOneTwo
  | .inr _ => posTwoTwo

/-- Parent map on `MergeVertex 2` merging $\{0, 2\}$ at height $1$ and $\{0, 1, 2\}$ at height $2$.
-/
def swapParentTwo (u : MergeVertex 2) (_ : u ≠ rootVertex 2) : FinPos 2 :=
  match u with
  | .inl 0 => posOneTwo
  | .inl 1 => posTwoTwo
  | .inl 2 => posOneTwo
  | .inr _ => posTwoTwo

/-- Comb merge tree on $3$ leaves ($n = 2$), merging $\{0, 1\}$ at height $1$ and $\{0, 1, 2\}$ at
height $2$. -/
def canonicalTreeTwo : CombMergeTree 2 :=
  CombMergeTree.ofParentMap canonicalParentTwo
    (fun u hu ↦ by
      rcases u with i | j
      · fin_cases i <;> trivial
      · have hj1 : 1 ≤ j.1 := j.one_le
        have hj2 : j.1 ≤ 2 := j.val_le
        have hne2 : j.1 ≠ 2 := fun h ↦ hu (congrArg Sum.inr (Subtype.ext h))
        change j.1 < (canonicalParentTwo (.inr j) hu).1
        simp only [canonicalParentTwo, FinPos.val_mkPos]
        omega)
    (fun j ↦ by
      have hj1 : 1 ≤ j.1 := j.one_le
      have hj2 : j.1 ≤ 2 := j.val_le
      rcases Nat.eq_or_lt_of_le hj1 with h1 | h1
      · have hj_eq : j = posOneTwo := Subtype.ext h1.symm
        subst hj_eq
        decide
      · have hj_eq : j = posTwoTwo := Subtype.ext (by change j.1 = 2; omega)
        subst hj_eq
        decide)

/-- Alternative merge tree on $3$ leaves ($n = 2$), merging $\{1, 2\}$ at height $1$ and
$\{0, 1, 2\}$ at height $2$. -/
def altTreeTwo : CombMergeTree 2 :=
  CombMergeTree.ofParentMap altParentTwo
    (fun u hu ↦ by
      rcases u with i | j
      · fin_cases i <;> trivial
      · have hj1 : 1 ≤ j.1 := j.one_le
        have hj2 : j.1 ≤ 2 := j.val_le
        have hne2 : j.1 ≠ 2 := fun h ↦ hu (congrArg Sum.inr (Subtype.ext h))
        change j.1 < (altParentTwo (.inr j) hu).1
        simp only [altParentTwo, FinPos.val_mkPos]
        omega)
    (fun j ↦ by
      have hj1 : 1 ≤ j.1 := j.one_le
      have hj2 : j.1 ≤ 2 := j.val_le
      rcases Nat.eq_or_lt_of_le hj1 with h1 | h1
      · have hj_eq : j = posOneTwo := Subtype.ext h1.symm
        subst hj_eq
        decide
      · have hj_eq : j = posTwoTwo := Subtype.ext (by change j.1 = 2; omega)
        subst hj_eq
        decide)

/-- Third merge tree on $3$ leaves ($n = 2$), merging $\{0, 2\}$ at height $1$ and
$\{0, 1, 2\}$ at height $2$. -/
def swapTreeTwo : CombMergeTree 2 :=
  CombMergeTree.ofParentMap swapParentTwo
    (fun u hu ↦ by
      rcases u with i | j
      · fin_cases i <;> trivial
      · have hj1 : 1 ≤ j.1 := j.one_le
        have hj2 : j.1 ≤ 2 := j.val_le
        have hne2 : j.1 ≠ 2 := fun h ↦ hu (congrArg Sum.inr (Subtype.ext h))
        change j.1 < (swapParentTwo (.inr j) hu).1
        simp only [swapParentTwo, FinPos.val_mkPos]
        omega)
    (fun j ↦ by
      have hj1 : 1 ≤ j.1 := j.one_le
      have hj2 : j.1 ≤ 2 := j.val_le
      rcases Nat.eq_or_lt_of_le hj1 with h1 | h1
      · have hj_eq : j = posOneTwo := Subtype.ext h1.symm
        subst hj_eq
        decide
      · have hj_eq : j = posTwoTwo := Subtype.ext (by change j.1 = 2; omega)
        subst hj_eq
        decide)

private lemma perm_finPos_two_eq_one_of_symm_one {σ : CombBarcode 2}
    (h1 : σ.symm posOneTwo = posOneTwo) : σ = 1 := by
  apply Equiv.ext
  intro i
  have hi1 : 1 ≤ i.1 := i.one_le
  have hi2 : i.1 ≤ 2 := i.val_le
  rcases Nat.eq_or_lt_of_le hi1 with h | h
  · have hi_eq : i = posOneTwo := Subtype.ext h.symm
    subst hi_eq
    exact (σ.symm_apply_eq.mp h1).symm
  · have hi_eq : i = posTwoTwo := Subtype.ext (by change i.1 = 2; omega)
    subst hi_eq
    have hne : σ posTwoTwo ≠ posOneTwo := fun heq ↦ by
      have heq' : posTwoTwo = posOneTwo := (σ.symm_apply_eq.mpr heq.symm).symm.trans h1
      have hval : (2 : ℕ) = 1 := congrArg Subtype.val heq'
      omega
    have hs1 : 1 ≤ (σ posTwoTwo).1 := (σ posTwoTwo).one_le
    have hs2 : (σ posTwoTwo).1 ≤ 2 := (σ posTwoTwo).val_le
    apply Subtype.ext
    have hval : (σ posTwoTwo).1 ≠ 1 := fun hv ↦ hne (Subtype.ext hv)
    change (σ posTwoTwo).1 = 2
    omega

private lemma perm_finPos_two_eq_swap_of_symm_one {σ : CombBarcode 2}
    (h1 : σ.symm posOneTwo = posTwoTwo) : σ = Equiv.swap posOneTwo posTwoTwo := by
  apply Equiv.ext
  intro i
  have hi1 : 1 ≤ i.1 := i.one_le
  have hi2 : i.1 ≤ 2 := i.val_le
  rcases Nat.eq_or_lt_of_le hi1 with h | h
  · have hi_eq : i = posOneTwo := Subtype.ext h.symm
    subst hi_eq
    rw [Equiv.swap_apply_left]
    have hne : σ posOneTwo ≠ posOneTwo := fun heq ↦ by
      have heq' : posOneTwo = posTwoTwo := (σ.symm_apply_eq.mpr heq.symm).symm.trans h1
      have hval : (1 : ℕ) = 2 := congrArg Subtype.val heq'
      omega
    have hs1 : 1 ≤ (σ posOneTwo).1 := (σ posOneTwo).one_le
    have hs2 : (σ posOneTwo).1 ≤ 2 := (σ posOneTwo).val_le
    apply Subtype.ext
    have hval : (σ posOneTwo).1 ≠ 1 := fun hv ↦ hne (Subtype.ext hv)
    change (σ posOneTwo).1 = 2
    omega
  · have hi_eq : i = posTwoTwo := Subtype.ext (by change i.1 = 2; omega)
    subst hi_eq
    rw [Equiv.swap_apply_right]
    exact (σ.symm_apply_eq.mp h1).symm

private lemma dyingLeaf_stage_one_mem_elderSubsetMap {T : CombMergeTree 2} :
    T.persistence.symm posOneTwo ∈
      elderSubsetMap 2 ((T.toPartialMergeTree.prefixStage 1).leafPartition) := by
  rw [CombMergeTree.persistence_symm_apply]
  have hlev : (posOneTwo : FinPos 2).1 ≤ T.toPartialMergeTree.stageLevel := by
    change (posOneTwo : FinPos 2).1 ≤
      (⟨T.stage 2, ⟨T, 2, le_rfl, rfl⟩⟩ : PartialMergeTree 2).stageLevel
    rw [T.stageLevel_mk_stage le_rfl]
    decide
  have hstep := elderSubsetMap_leafPartition_prefixStage_succ T.toPartialMergeTree posOneTwo hlev
  change T.toPartialMergeTree.dyingLeaf posOneTwo _ ∈
    elderSubsetMap 2 (T.toPartialMergeTree.prefixStage (posOneTwo : FinPos 2).1).leafPartition
  rw [hstep.1]
  exact mem_insert_self _ _

private lemma not_reachable_stage_one_of_not_adj {T : CombMergeTree 2}
    {a b : Fin 3} (hab : a ≠ b)
    (ha : ¬ T.graph.Adj (.inl a) (.inr posOneTwo)) :
    ¬ ((T.toPartialMergeTree.prefixStage 1).subgraph.coe.Reachable
      ⟨.inl a, (T.toPartialMergeTree.prefixStage 1).inl_mem_verts a⟩
      ⟨.inl b, (T.toPartialMergeTree.prefixStage 1).inl_mem_verts b⟩) := by
  rintro ⟨p⟩
  cases p with
  | nil => exact hab rfl
  | @cons _ w _ hadj _ =>
      obtain ⟨_, _, hadj_T⟩ := (Subgraph.induce_adj ..).mp hadj
      have hadj_g : T.graph.Adj (.inl a) w.1 := ((T.stage_adj).mp hadj_T).2.2
      rcases w with ⟨i | j, hw⟩
      · exact T.no_leaf_adj a i hadj_g
      · rw [PartialMergeTree.inr_mem_verts_iff, PartialMergeTree.stageLevel_prefixStage] at hw
        have hj1 : 1 ≤ j.1 := j.one_le
        have hj_eq : j = posOneTwo := Subtype.ext (by change j.1 = 1; omega)
        subst hj_eq
        exact ha hadj_g

/-- The comb merge tree `canonicalTreeTwo` on $3$ leaves ($n = 2$) has the identity barcode
`1 : CombBarcode 2`. -/
theorem canonicalTreeTwo_persistence : canonicalTreeTwo.persistence = 1 := by
  apply perm_finPos_two_eq_one_of_symm_one
  have hmem := dyingLeaf_stage_one_mem_elderSubsetMap (T := canonicalTreeTwo)
  rw [mem_elderSubsetMap_iff] at hmem
  obtain ⟨x, hx_part, hlt⟩ := hmem
  have hd_le : (canonicalTreeTwo.persistence.symm posOneTwo).1 ≤ 2 :=
    (canonicalTreeTwo.persistence.symm posOneTwo).val_le
  have hd_pos : 1 ≤ (canonicalTreeTwo.persistence.symm posOneTwo).1 :=
    (canonicalTreeTwo.persistence.symm posOneTwo).one_le
  by_cases h1 : (canonicalTreeTwo.persistence.symm posOneTwo).1 = 1
  · exact Subtype.ext h1
  · exfalso
    have hd2 : (canonicalTreeTwo.persistence.symm posOneTwo).1 = 2 := by omega
    have hidx : (⟨(canonicalTreeTwo.persistence.symm posOneTwo).1,
        Nat.lt_succ_of_le hd_le⟩ : Fin 3) = 2 := Fin.ext hd2
    rw [hidx, PartialMergeTree.mem_part_leafPartition_iff] at hx_part
    have hne : (2 : Fin 3) ≠ x := fun h ↦ by
      rw [hidx] at hlt
      subst h
      exact lt_irrefl _ hlt
    refine not_reachable_stage_one_of_not_adj (T := canonicalTreeTwo) hne ?_ hx_part
    intro hadj
    rcases hadj with ⟨_, h⟩ | ⟨_, h⟩
    · have hv := congrArg (fun j : FinPos 2 ↦ j.1) (Sum.inr.inj h)
      simp [canonicalParentTwo] at hv
    · nomatch h

/-- `altTreeTwo` and `swapTreeTwo` are distinct combinatorial merge trees on $3$ leaves. -/
theorem altTreeTwo_ne_swapTreeTwo : altTreeTwo ≠ swapTreeTwo := by
  intro heq
  have hadj : altTreeTwo.graph.Adj (.inl 1) (.inr posOneTwo) :=
    Or.inl ⟨by simp [rootVertex_def], rfl⟩
  rw [heq] at hadj
  rcases hadj with ⟨_, h⟩ | ⟨_, h⟩
  · have hv := congrArg (fun j : FinPos 2 ↦ j.1) (Sum.inr.inj h)
    simp [swapParentTwo] at hv
  · nomatch h

/-- Both distinct merge trees `altTreeTwo` and `swapTreeTwo` map to the same transposition
barcode `(1 2)` under the Elder-Rule persistence map (exhibiting a nontrivial persistence fiber
of cardinality at least $2$). -/
theorem altTreeTwo_persistence_eq_swapTreeTwo :
    altTreeTwo.persistence = swapTreeTwo.persistence ∧
      altTreeTwo.persistence = Equiv.swap posOneTwo posTwoTwo := by
  have halt : altTreeTwo.persistence = Equiv.swap posOneTwo posTwoTwo := by
    apply perm_finPos_two_eq_swap_of_symm_one
    have hmem := dyingLeaf_stage_one_mem_elderSubsetMap (T := altTreeTwo)
    rw [mem_elderSubsetMap_iff] at hmem
    obtain ⟨x, hx_part, hlt⟩ := hmem
    have hd_le : (altTreeTwo.persistence.symm posOneTwo).1 ≤ 2 :=
      (altTreeTwo.persistence.symm posOneTwo).val_le
    have hd_pos : 1 ≤ (altTreeTwo.persistence.symm posOneTwo).1 :=
      (altTreeTwo.persistence.symm posOneTwo).one_le
    by_cases h1 : (altTreeTwo.persistence.symm posOneTwo).1 = 1
    · exfalso
      have hidx : (⟨(altTreeTwo.persistence.symm posOneTwo).1,
          Nat.lt_succ_of_le hd_le⟩ : Fin 3) = 1 := Fin.ext h1
      rw [hidx] at hx_part hlt
      have hx0 : x = 0 := Fin.ext (by
        have hlt' := Fin.lt_def.mp hlt
        change x.1 < 1 at hlt'
        change x.1 = 0
        omega)
      subst hx0
      rw [PartialMergeTree.mem_part_leafPartition_iff] at hx_part
      refine not_reachable_stage_one_of_not_adj (T := altTreeTwo) (by decide) ?_ hx_part.symm
      intro hadj
      rcases hadj with ⟨_, h⟩ | ⟨_, h⟩
      · have hv := congrArg (fun j : FinPos 2 ↦ j.1) (Sum.inr.inj h)
        simp [altParentTwo] at hv
      · nomatch h
    · exact Subtype.ext (by change (altTreeTwo.persistence.symm posOneTwo).1 = 2; omega)
  have hswap : swapTreeTwo.persistence = Equiv.swap posOneTwo posTwoTwo := by
    apply perm_finPos_two_eq_swap_of_symm_one
    have hmem := dyingLeaf_stage_one_mem_elderSubsetMap (T := swapTreeTwo)
    rw [mem_elderSubsetMap_iff] at hmem
    obtain ⟨x, hx_part, hlt⟩ := hmem
    have hd_le : (swapTreeTwo.persistence.symm posOneTwo).1 ≤ 2 :=
      (swapTreeTwo.persistence.symm posOneTwo).val_le
    have hd_pos : 1 ≤ (swapTreeTwo.persistence.symm posOneTwo).1 :=
      (swapTreeTwo.persistence.symm posOneTwo).one_le
    by_cases h1 : (swapTreeTwo.persistence.symm posOneTwo).1 = 1
    · exfalso
      have hidx : (⟨(swapTreeTwo.persistence.symm posOneTwo).1,
          Nat.lt_succ_of_le hd_le⟩ : Fin 3) = 1 := Fin.ext h1
      rw [hidx] at hx_part hlt
      have hx0 : x = 0 := Fin.ext (by
        have hlt' := Fin.lt_def.mp hlt
        change x.1 < 1 at hlt'
        change x.1 = 0
        omega)
      subst hx0
      rw [PartialMergeTree.mem_part_leafPartition_iff] at hx_part
      refine not_reachable_stage_one_of_not_adj (T := swapTreeTwo) (by decide) ?_ hx_part
      intro hadj
      rcases hadj with ⟨_, h⟩ | ⟨_, h⟩
      · have hv := congrArg (fun j : FinPos 2 ↦ j.1) (Sum.inr.inj h)
        simp [swapParentTwo] at hv
      · nomatch h
    · exact Subtype.ext (by change (swapTreeTwo.persistence.symm posOneTwo).1 = 2; omega)
  exact ⟨halt.trans hswap.symm, halt⟩

end ConcreteTwoLeaves

/-! ### 3. Counterexamples for Section 2 statement discrepancies -/

section ErrataCounterexamples

private def finsetOrderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) : Finset α ≃o Finset β where
  toEquiv :=
    { toFun := fun s ↦ s.map e.toEquiv.toEmbedding
      invFun := fun t ↦ t.map e.symm.toEquiv.toEmbedding
      left_inv := fun s ↦ by
        ext x
        simp
      right_inv := fun t ↦ by
        ext y
        simp }
  map_rel_iff' := Finset.map_subset_map

private lemma finsetOrderIso_bot {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) :
    finsetOrderIso e ⊥ = ⊥ := by
  ext x
  simp [finsetOrderIso]

private lemma finsetOrderIso_top {α β : Type*} [PartialOrder α] [PartialOrder β]
    [Fintype α] [Fintype β] (e : α ≃o β) :
    finsetOrderIso e ⊤ = ⊤ := by
  ext y
  simp only [finsetOrderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, top_eq_univ, mem_map, mem_univ,
    RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk, true_and, iff_true]
  exact ⟨e.symm y, e.apply_symm_apply y⟩

private lemma orderIso_covBy {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q)
    {a b : P} (h : a ⋖ b) : e a ⋖ e b := by
  refine ⟨e.strictMono h.lt, fun z haz hzb ↦ ?_⟩
  have h1 : a < e.symm z := by
    rw [← e.symm_apply_apply a]
    exact e.symm.strictMono haz
  have h2 : e.symm z < b := by
    rw [← e.symm_apply_apply b]
    exact e.symm.strictMono hzb
  exact h.2 h1 h2

private abbrev orderIsoToOrderHom {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    P →o Q where
  toFun := e
  monotone' := e.monotone

private def orderHomConj {α β γ δ : Type*} [Preorder α] [Preorder β] [Preorder γ] [Preorder δ]
    (e₁ : α ≃o β) (e₂ : γ ≃o δ) (f : β →o δ) : α →o γ where
  toFun a := e₂.symm (f (e₁ a))
  monotone' _ _ h := e₂.symm.map_rel_iff.mpr (f.monotone (e₁.map_rel_iff.mpr h))

private lemma orderHomConj_apply {α β γ δ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    [Preorder δ] (e₁ : α ≃o β) (e₂ : γ ≃o δ) (f : β →o δ) (a : α) :
    orderHomConj e₁ e₂ f a = e₂.symm (f (e₁ a)) := rfl

private noncomputable def botPathCongr {P Q : Type*} [PartialOrder P] [OrderBot P]
    [PartialOrder Q] [OrderBot Q] (e : P ≃o Q) (he : e ⊥ = ⊥) :
    Order.BotPath P ≃o Order.BotPath Q where
  toFun := Order.BasedPath.map (orderIsoToOrderHom e) he
    (fun _ _ h ↦ Or.inr (orderIso_covBy e h))
  invFun := Order.BasedPath.map (orderIsoToOrderHom e.symm)
    (by
      change e.symm ⊥ = ⊥
      rw [← he]
      exact e.symm_apply_apply ⊥)
    (fun _ _ h ↦ Or.inr (orderIso_covBy e.symm h))
  left_inv γ := by
    apply Order.BasedPath.ext
    intro x
    simp only [Order.BasedPath.mem_map]
    exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  right_inv δ := by
    apply Order.BasedPath.ext
    intro y
    simp only [Order.BasedPath.mem_map]
    exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  map_rel_iff' {γ₁ γ₂} := by
    change Order.BasedPath.map (orderIsoToOrderHom e) he
        (fun _ _ hc ↦ Or.inr (orderIso_covBy e hc)) γ₁ ≤
      Order.BasedPath.map (orderIsoToOrderHom e) he
        (fun _ _ hc ↦ Or.inr (orderIso_covBy e hc)) γ₂ ↔ γ₁ ≤ γ₂
    constructor
    · intro h x hx
      have hmem := h (Order.BasedPath.mem_map.mpr ⟨x, hx, rfl⟩)
      obtain ⟨z, hz, heq⟩ := Order.BasedPath.mem_map.mp hmem
      exact e.injective heq ▸ hz
    · intro h
      exact (Order.BasedPath.map (orderIsoToOrderHom e) he
        (fun _ _ hc ↦ Or.inr (orderIso_covBy e hc))).monotone h

private lemma endpoint_botPathCongr {P Q : Type*} [PartialOrder P] [OrderBot P]
    [PartialOrder Q] [OrderBot Q] (e : P ≃o Q) (he : e ⊥ = ⊥) (γ : Order.BotPath P) :
    (botPathCongr e he γ).endpoint = e γ.endpoint := by
  change (Order.BasedPath.map (orderIsoToOrderHom e) he
    (fun _ _ h ↦ Or.inr (orderIso_covBy e h)) γ).endpoint = e γ.endpoint
  exact Order.BasedPath.endpoint_map (orderIsoToOrderHom e) he
    (fun _ _ h ↦ Or.inr (orderIso_covBy e h)) γ

/-- Counterexample to defining based paths as order-convex ("interval") chains in `SubsetLattice 2`:
no subset $C \subseteq \Pi_2$ is simultaneously a chain, order-convex in $\Pi_2$, has least
element $\emptyset$, and contains $\top = [2]$. -/
theorem not_exists_ordConnected_chain_top_subsetLattice_two :
    ¬ ∃ C : Set (SubsetLattice 2),
      IsChain (· ≤ ·) C ∧ C.OrdConnected ∧ IsLeast C ⊥ ∧ (⊤ : SubsetLattice 2) ∈ C := by
  rintro ⟨C, hchain, hconn, hleast, htop⟩
  let e : SubsetLattice 2 ≃o Finset (Fin 2) := finsetOrderIso FinPos.orderIsoFin
  refine Order.not_exists_ordConnected_chain_top_finset_fin_two
    ⟨e '' C, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hne
    obtain ⟨A, hA, rfl⟩ := hx
    obtain ⟨B, hB, rfl⟩ := hy
    have hAB : A ≠ B := fun h ↦ hne (congrArg e h)
    exact (hchain hA hB hAB).imp (fun h ↦ e.map_rel_iff.mpr h) (fun h ↦ e.map_rel_iff.mpr h)
  · refine ⟨fun x hx y hy z hz ↦ ?_⟩
    obtain ⟨A, hA, rfl⟩ := hx
    obtain ⟨B, hB, rfl⟩ := hy
    refine ⟨e.symm z, hconn.out hA hB ⟨e.le_symm_apply.mpr hz.1, e.symm_apply_le.mpr hz.2⟩,
      e.apply_symm_apply z⟩
  · refine ⟨⟨⊥, hleast.1, finsetOrderIso_bot FinPos.orderIsoFin⟩, fun x hx ↦ ?_⟩
    obtain ⟨A, hA, rfl⟩ := hx
    rw [← finsetOrderIso_bot FinPos.orderIsoFin]
    exact e.map_rel_iff.mpr (hleast.2 hA)
  · rw [← finsetOrderIso_top FinPos.orderIsoFin]
    exact ⟨⊤, htop, rfl⟩

/-- Counterexample to lift uniqueness for arbitrary monotone maps without cover-or-collapse:
there exists a bounded lattice homomorphism $f : \Pi_1 \to \Pi_2$ (`SubsetLattice 1 →o
SubsetLattice 2`) preserving $\bot$ and $\top$ that admits two distinct monotone lifts
$g_1 \neq g_2 : \tilde{\Pi}_1 \to \tilde{\Pi}_2$ with $\pi_{\Pi_2} \circ g_i = f \circ \pi_{\Pi_1}$.
-/
theorem exists_ne_monotone_lift_subsetLattice_one_two :
    ∃ (f : SubsetLattice 1 →o SubsetLattice 2),
      f ⊥ = ⊥ ∧ f ⊤ = ⊤ ∧
      ∃ g₁ g₂ : Order.BotPath (SubsetLattice 1) →o Order.BotPath (SubsetLattice 2),
        g₁ ≠ g₂ ∧
        (∀ γ, (g₁ γ).endpoint = f γ.endpoint) ∧
        (∀ γ, (g₂ γ).endpoint = f γ.endpoint) := by
  let e₁ : SubsetLattice 1 ≃o Finset (Fin 1) := finsetOrderIso FinPos.orderIsoFin
  let e₂ : SubsetLattice 2 ≃o Finset (Fin 2) := finsetOrderIso FinPos.orderIsoFin
  obtain ⟨f₀, g₁₀, g₂₀, hf₀_bot, hf₀_top, -, -, hg_ne, hg₁_end, hg₂_end⟩ :=
    Order.exists_ne_monotone_lift_finset_fin_one_two
  let f : SubsetLattice 1 →o SubsetLattice 2 := orderHomConj e₁ e₂ f₀
  have hf_bot : f ⊥ = ⊥ := by
    rw [orderHomConj_apply, finsetOrderIso_bot]
    change e₂.symm (f₀ ∅) = ⊥
    rw [hf₀_bot]
    change e₂.symm ⊥ = ⊥
    rw [← finsetOrderIso_bot FinPos.orderIsoFin, OrderIso.symm_apply_apply]
  have hf_top : f ⊤ = ⊤ := by
    rw [orderHomConj_apply, finsetOrderIso_top]
    have htop1 : (⊤ : Finset (Fin 1)) = {0} := by decide
    have htop2 : (⊤ : Finset (Fin 2)) = {0, 1} := by decide
    rw [htop1, hf₀_top, ← htop2, ← finsetOrderIso_top FinPos.orderIsoFin, OrderIso.symm_apply_apply]
  let liftE₁ : Order.BotPath (SubsetLattice 1) ≃o Order.BotPath (Finset (Fin 1)) :=
    botPathCongr e₁ (finsetOrderIso_bot FinPos.orderIsoFin)
  let liftE₂ : Order.BotPath (SubsetLattice 2) ≃o Order.BotPath (Finset (Fin 2)) :=
    botPathCongr e₂ (finsetOrderIso_bot FinPos.orderIsoFin)
  let g₁ : Order.BotPath (SubsetLattice 1) →o Order.BotPath (SubsetLattice 2) :=
    orderHomConj liftE₁ liftE₂ g₁₀
  let g₂ : Order.BotPath (SubsetLattice 1) →o Order.BotPath (SubsetLattice 2) :=
    orderHomConj liftE₁ liftE₂ g₂₀
  refine ⟨f, hf_bot, hf_top, g₁, g₂, fun heq ↦ hg_ne ?_, fun γ ↦ ?_, fun γ ↦ ?_⟩
  · exact DFunLike.ext g₁₀ g₂₀ fun δ ↦ by
      have hγ := DFunLike.congr_fun heq (liftE₁.symm δ)
      rw [orderHomConj_apply, orderHomConj_apply, OrderIso.apply_symm_apply] at hγ
      exact liftE₂.symm.injective hγ
  · rw [orderHomConj_apply, orderHomConj_apply]
    apply e₂.injective
    rw [OrderIso.apply_symm_apply,
      ← endpoint_botPathCongr e₂ (finsetOrderIso_bot FinPos.orderIsoFin),
      OrderIso.apply_symm_apply, hg₁_end,
      endpoint_botPathCongr e₁ (finsetOrderIso_bot FinPos.orderIsoFin)]
  · rw [orderHomConj_apply, orderHomConj_apply]
    apply e₂.injective
    rw [OrderIso.apply_symm_apply,
      ← endpoint_botPathCongr e₂ (finsetOrderIso_bot FinPos.orderIsoFin),
      OrderIso.apply_symm_apply, hg₂_end,
      endpoint_botPathCongr e₁ (finsetOrderIso_bot FinPos.orderIsoFin)]

end ErrataCounterexamples

end Papers.arxiv_2203_00643
