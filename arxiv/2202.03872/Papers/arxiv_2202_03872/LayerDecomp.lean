module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingli Ran, Yaoyao Zhang, Zhao Zhang, "A
   parallel algorithm for minimum weight set cover with small neighborhood property",
   arXiv:2202.03872, https://arxiv.org/abs/2202.03872. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03872.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layer Decomposition, Testing Procedure (Lemma 2.7), Interval Cover Remark, and Example 2.3

Formalizes the remainder of Section 2 of Ran, Zhang, and Zhang (`arXiv:2202.03872`):

* Bounded-witness and element-witness characterizations of `τ`-SNC elements, yielding a
  computable parallel test on at most `n ^ (τ + 2)` tasks (`n^{O(τ)}` machines).
* Definition 2.6 (`def1223-1`, `main.tex:184-186`): Layer decomposition `Z₁, ..., Z_L`,
  layer depth `L`, layer level `L(e)`, and sub-instance depth monotonicity `L(G') ≤ L(G)`.
* Lemma 2.7 (`lem1`, `main.tex:188-190`): Computable peeling procedure testing `τ`-SNC and
  returning `Z₁, ..., Z_L` in `L` iterations with `≤ n ^ (τ + 2)` parallel tasks per iteration.
* Remark 2.5 (`main.tex:178-180`): Interval cover instances have the `1`-SNC property.
* Example 2.3 (`eg0112-2`, `main.tex:167-169`) and Figure 1 (`fig0112-1`, `main.tex:128-157`).

## Main definitions

* `Papers.arxiv_2202_03872.sncTestTasks`, `isTauSNCBool`, `sncElements`: decidable parallel
  `τ`-SNC element test and layer extractor.
* `Papers.arxiv_2202_03872.IsLayerDecomp`, `layerDecompAlg`, `layerDecomp`, `layerDepth`,
  `upperUnion`, `layerLevel`: canonical layer decomposition and peeling procedure.
* `Papers.arxiv_2202_03872.IsInterval`, `fig1System`: interval cover and Figure 1 instance.

## Main results

* `Papers.arxiv_2202_03872.isTauSNCElement_iff_no_shattered`: element-witness characterization.
* `Papers.arxiv_2202_03872.lemma_lem1_layerDecompAlg`: Lemma 2.7 (`lem1`).
* `Papers.arxiv_2202_03872.layerDepth_subinstance_le`: monotonicity `L(G') ≤ L(G)`.
* `Papers.arxiv_2202_03872.intervalCover_hasOneSNC`: Remark 2.5 (`1`-SNC for interval cover).
* `Papers.arxiv_2202_03872.fig1_eg0112_2_verified`: Example 2.3 verification.
-/

public section

namespace Papers.arxiv_2202_03872

section WitnessTasks

variable {α : Type*}

/-- Parallel task space for testing `τ`-SNC on remaining element set `X'`: all pairs `(e, Y)`
with `e ∈ X'` and `Y ⊆ X'` of cardinality `τ + 1` (`main.tex:188-190`, `lem1`). -/
def sncTestTasks (X' : Finset α) (τ : ℕ) : Finset (α × Finset α) :=
  X' ×ˢ X'.powersetCard (τ + 1)

/-- The parallel task space per iteration has size at most `|X'| ^ (τ + 2)` (`n^{O(τ)}` machines,
`main.tex:188-190`, `lem1`). -/
theorem card_sncTestTasks_le (X' : Finset α) (τ : ℕ) :
    (sncTestTasks X' τ).card ≤ X'.card ^ (τ + 2) := by
  unfold sncTestTasks
  rw [Finset.card_product, Finset.card_powersetCard]
  calc X'.card * X'.card.choose (τ + 1)
      ≤ X'.card * X'.card ^ (τ + 1) := Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
    _ = X'.card ^ (τ + 2) := by ring

end WitnessTasks

section WitnessCharacterization

variable {α : Type*} [DecidableEq α]

/-- Bounded-size witness characterization: `e` is `τ`-SNC in `X'` iff `RN(e, X', S')` is
`τ`-collapsible for every subcollection `S' ⊆ N_S(e)` of cardinality at most `τ + 1`. -/
theorem isTauSNCElement_iff_card_le_succ {S : Finset (Finset α)} {τ : ℕ} {X' : Finset α}
    {e : α} :
    IsTauSNCElement S τ X' e ↔
      e ∈ X' ∧ ∀ S' ⊆ neighborhood S e, S'.card ≤ τ + 1 → IsTauCollapsible τ e X' S' := by
  rw [isTauSNCElement_iff]
  constructor
  · rintro ⟨he, h⟩
    exact ⟨he, fun S' hS' _ => h S' hS'⟩
  · rintro ⟨he, hbound⟩
    refine ⟨he, fun S' hS' => ?_⟩
    induction hcard : S'.card using Nat.strong_induction_on generalizing S' with
    | _ k ih =>
      by_cases hk : k ≤ τ + 1
      · exact hbound S' hS' (hcard ▸ hk)
      · have hne : S'.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨T₀, hT₀⟩ := hne
        have hlt : (S'.erase T₀).card < k := by
          rw [Finset.card_erase_of_mem hT₀, hcard]
          omega
        obtain ⟨B, hB⟩ := isTauCollapsible_iff.mp <|
          ih (S'.erase T₀).card hlt (S'.erase T₀)
            ((Finset.erase_subset T₀ S').trans hS') rfl
        obtain ⟨hBsub, hBcard, hBcov⟩ := isBaseGroupSet_iff.mp hB
        let T := insert T₀ B
        have hTsub : T ⊆ S' := by
          intro U hU
          rcases Finset.mem_insert.mp hU with rfl | hUB
          · exact hT₀
          · exact Finset.erase_subset T₀ S' (neighborhood_subset _ _ (hBsub hUB))
        have hTcard : T.card ≤ τ + 1 := (Finset.card_insert_le T₀ B).trans (by omega)
        obtain ⟨B', hB'⟩ := isTauCollapsible_iff.mp (hbound T (hTsub.trans hS') hTcard)
        obtain ⟨hB'sub, hB'card, hB'cov⟩ := isBaseGroupSet_iff.mp hB'
        rw [isTauCollapsible_iff]
        refine ⟨B', isBaseGroupSet_iff.mpr ⟨hB'sub.trans (neighborhood_mono hTsub e), hB'card, ?_⟩⟩
        intro x hx
        apply hB'cov
        rw [mem_restrictedNeighborhood_iff] at hx ⊢
        obtain ⟨hxX', U, hUS', heU, hxU⟩ := hx
        refine ⟨hxX', ?_⟩
        by_cases hUT₀ : U = T₀
        · rw [hUT₀] at heU hxU
          exact ⟨T₀, Finset.mem_insert_self T₀ B, heU, hxU⟩
        · have hxErase : x ∈ restrictedNeighborhood e X' (S'.erase T₀) :=
            mem_restrictedNeighborhood_iff.mpr
              ⟨hxX', U, Finset.mem_erase.mpr ⟨hUT₀, hUS'⟩, heU, hxU⟩
          obtain ⟨V, hVB, hxV⟩ := mem_coverUnion_iff.mp (hBcov hxErase)
          have hVmem := mem_neighborhood_iff.mp (hBsub hVB)
          exact ⟨V, Finset.mem_insert_of_mem hVB, hVmem.2, hxV⟩

/-- Element-witness characterization of `τ`-SNC elements: `e ∈ X'` is `τ`-SNC in `X'` iff no
`(τ + 1)`-element subset `Y ⊆ X'` is shattered by singletons from `N_S(e)` (meaning for every
`y ∈ Y`, some `T ∈ N_S(e)` satisfies `T ∩ Y = {y}`). -/
theorem isTauSNCElement_iff_no_shattered {S : Finset (Finset α)} {τ : ℕ} {X' : Finset α}
    {e : α} :
    IsTauSNCElement S τ X' e ↔
      e ∈ X' ∧ ¬ ∃ Y ∈ X'.powersetCard (τ + 1),
        ∀ y ∈ Y, ∃ T ∈ neighborhood S e, T ∩ Y = {y} := by
  rw [isTauSNCElement_iff_card_le_succ]
  constructor
  · rintro ⟨he, hbound⟩
    refine ⟨he, ?_⟩
    rintro ⟨Y, hYmem, hshat⟩
    rw [Finset.mem_powersetCard] at hYmem
    obtain ⟨hYX', hYcard⟩ := hYmem
    classical
    choose f hf using fun y : Y => hshat y.1 y.2
    let S' : Finset (Finset α) := Finset.univ.image f
    have hS'sub : S' ⊆ neighborhood S e := by
      intro T hT
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hT
      exact (hf y).1
    have hS'card : S'.card ≤ τ + 1 := by
      calc S'.card ≤ (Finset.univ : Finset Y).card := Finset.card_image_le
        _ = Y.card := by simp
        _ = τ + 1 := hYcard
    obtain ⟨B, hB⟩ := isTauCollapsible_iff.mp (hbound S' hS'sub hS'card)
    obtain ⟨hBsub, hBcard, hBcov⟩ := isBaseGroupSet_iff.mp hB
    have hYsub : Y ⊆ coverUnion B := by
      intro y hy
      apply hBcov
      rw [mem_restrictedNeighborhood_iff]
      refine ⟨hYX' hy, f ⟨y, hy⟩, Finset.mem_image_of_mem f (Finset.mem_univ _), ?_, ?_⟩
      · exact (mem_neighborhood_iff.mp (hf ⟨y, hy⟩).1).2
      · have hiy : y ∈ f ⟨y, hy⟩ ∩ Y := by
          rw [(hf ⟨y, hy⟩).2]
          exact Finset.mem_singleton_self y
        exact (Finset.mem_inter.mp hiy).1
    have hinj : ∀ y ∈ Y, ∃ T ∈ B, T ∩ Y = {y} := by
      intro y hy
      obtain ⟨T, hTB, hyT⟩ := mem_coverUnion_iff.mp (hYsub hy)
      have hTS' : T ∈ S' := (mem_neighborhood_iff.mp (hBsub hTB)).1
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hTS'
      have hyz : y ∈ f z ∩ Y := Finset.mem_inter.mpr ⟨hyT, hy⟩
      rw [(hf z).2, Finset.mem_singleton] at hyz
      subst hyz
      exact ⟨f z, hTB, (hf z).2⟩
    choose g hg using fun y : Y => hinj y.1 y.2
    have hginj : Function.Injective g := by
      intro y₁ y₂ hEq
      have h1 : g y₁ ∩ Y = {y₁.1} := (hg y₁).2
      have h2 : g y₂ ∩ Y = {y₂.1} := (hg y₂).2
      rw [hEq] at h1
      exact Subtype.ext (Finset.singleton_injective (h1.symm.trans h2))
    have hcard_le : Y.card ≤ B.card := by
      calc Y.card = (Finset.univ : Finset Y).card := by simp
        _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hginj).symm
        _ ≤ B.card := Finset.card_le_card (by
            intro T hT
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hT
            exact (hg y).1)
    omega
  · rintro ⟨he, hno⟩
    refine ⟨he, fun S' hS' hS'card => ?_⟩
    by_cases hle : S'.card ≤ τ
    · exact isTauCollapsible_of_card_le ((Finset.card_le_card (neighborhood_subset S' e)).trans hle)
    · have heq : S'.card = τ + 1 := by omega
      by_contra hnotcol
      have hpriv : ∀ T ∈ S', ∃ y ∈ X', y ∈ T ∧ ∀ U ∈ S', U ≠ T → y ∉ U := by
        intro T hT
        by_contra hall
        push Not at hall
        apply hnotcol
        rw [isTauCollapsible_iff]
        refine ⟨S'.erase T, isBaseGroupSet_iff.mpr ⟨?_, ?_, ?_⟩⟩
        · intro U hU
          have hUS' := Finset.erase_subset T S' hU
          exact mem_neighborhood_iff.mpr ⟨hUS', (mem_neighborhood_iff.mp (hS' hUS')).2⟩
        · rw [Finset.card_erase_of_mem hT, heq]
          omega
        · intro x hx
          rw [mem_restrictedNeighborhood_iff] at hx
          obtain ⟨hxX', U, hUS', _, hxU⟩ := hx
          by_cases hUT : U = T
          · subst hUT
            obtain ⟨V, hVS', hVT, hxV⟩ := hall x hxX' hxU
            exact mem_coverUnion_iff.mpr ⟨V, Finset.mem_erase.mpr ⟨hVT, hVS'⟩, hxV⟩
          · exact mem_coverUnion_iff.mpr ⟨U, Finset.mem_erase.mpr ⟨hUT, hUS'⟩, hxU⟩
      classical
      choose y hy using fun T : S' => hpriv T.1 T.2
      have hyinj : Function.Injective y := by
        intro T₁ T₂ hEq
        by_contra hne
        have hne' : T₁.1 ≠ T₂.1 := fun h => hne (Subtype.ext h)
        have hmem : y T₁ ∈ T₁.1 := (hy T₁).2.1
        have hnot : y T₂ ∉ T₁.1 := (hy T₂).2.2 T₁.1 T₁.2 hne'
        rw [hEq] at hmem
        exact hnot hmem
      let Y : Finset α := Finset.univ.image y
      apply hno
      refine ⟨Y, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hx
        exact (hy T).1
      · rw [Finset.card_image_of_injective _ hyinj, Finset.card_univ, Fintype.card_coe, heq]
      · intro x hx
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨T.1, hS' T.2, ?_⟩
        ext z
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hzT, hzY⟩
          obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hzY
          by_contra hne
          have hUT : T.1 ≠ U.1 := fun h => hne (by congr 1; exact Subtype.ext h.symm)
          exact (hy U).2.2 T.1 T.2 hUT hzT
        · rintro rfl
          exact ⟨(hy T).2.1, Finset.mem_image_of_mem y (Finset.mem_univ T)⟩

/-- Computable boolean test for whether `e` is a `τ`-SNC element in `X'` (`lem1`). -/
def isTauSNCBool (S : Finset (Finset α)) (τ : ℕ) (X' : Finset α) (e : α) : Bool :=
  decide (e ∈ X') &&
    decide (((X'.powersetCard (τ + 1)).filter fun Y =>
      Y.filter (fun y => ((neighborhood S e).filter fun T => T ∩ Y = {y}).Nonempty) = Y) = ∅)

/-- Correctness of `isTauSNCBool`: returns `true` iff `IsTauSNCElement S τ X' e`. -/
theorem isTauSNCBool_eq_true_iff {S : Finset (Finset α)} {τ : ℕ} {X' : Finset α} {e : α} :
    isTauSNCBool S τ X' e = true ↔ IsTauSNCElement S τ X' e := by
  rw [isTauSNCElement_iff_no_shattered, isTauSNCBool]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.eq_empty_iff_forall_notMem,
    Finset.mem_filter, not_exists, not_and]
  refine and_congr Iff.rfl ⟨fun h Y hY hshat => ?_, fun h Y hY hfilt => ?_⟩
  · refine h Y hY ?_
    ext y
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hy
    obtain ⟨T, hT, hTY⟩ := hshat y hy
    exact ⟨T, Finset.mem_filter.mpr ⟨hT, hTY⟩⟩
  · refine h Y hY fun y hy => ?_
    have hy' : y ∈ Y.filter (fun y => ((neighborhood S e).filter fun T => T ∩ Y = {y}).Nonempty) :=
      hfilt.symm ▸ hy
    obtain ⟨T, hT⟩ := (Finset.mem_filter.mp hy').2
    exact ⟨T, (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2⟩

/-- The set of all `τ`-SNC elements in `X'` with respect to `S`. -/
def sncElements (S : Finset (Finset α)) (τ : ℕ) (X' : Finset α) : Finset α :=
  X'.filter fun e => isTauSNCBool S τ X' e

/-- Membership characterization for `sncElements`. -/
theorem mem_sncElements_iff {S : Finset (Finset α)} {τ : ℕ} {X' : Finset α} {e : α} :
    e ∈ sncElements S τ X' ↔ IsTauSNCElement S τ X' e := by
  simp only [sncElements, Finset.mem_filter, isTauSNCBool_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.mem, h⟩⟩

/-- `sncElements S τ X'` is a subset of `X'`. -/
theorem sncElements_subset (S : Finset (Finset α)) (τ : ℕ) (X' : Finset α) :
    sncElements S τ X' ⊆ X' := by
  intro e he
  exact (mem_sncElements_iff.mp he).mem

end WitnessCharacterization

section LayerDecomposition

variable {α : Type*} [DecidableEq α]

/-- Peeling iteration of the layer decomposition procedure (`def1223-1`, `lem1`): repeatedly
extracts `Z = sncElements S τ R` from remaining set `R`, returning `none` if `R` is nonempty
yet contains no `τ`-SNC element. -/
def layerDecompAux (S : Finset (Finset α)) (τ : ℕ) : ℕ → Finset α → Option (List (Finset α))
  | 0, R => if R = ∅ then some [] else none
  | fuel + 1, R =>
    if R = ∅ then some []
    else
      let Z := sncElements S τ R
      if Z.Nonempty then
        (layerDecompAux S τ fuel (R \ Z)).map (Z :: ·)
      else
        none

/-- The layer decomposition testing and extraction procedure of Lemma 2.7 (`lem1`,
`main.tex:188-190`). -/
def layerDecompAlg (G : SetSystem α) (τ : ℕ) : Option (List (Finset α)) :=
  layerDecompAux G.sets τ G.ground.card G.ground

/-- The union `⋃_{j=k}^{L-1} Z_j` of layers from index `k` upward (0-indexed). -/
def upperUnion (layers : List (Finset α)) (k : ℕ) : Finset α :=
  (layers.drop k).foldr (· ∪ ·) ∅

@[simp]
theorem upperUnion_nil (k : ℕ) : upperUnion ([] : List (Finset α)) k = ∅ := by
  simp [upperUnion]

theorem upperUnion_zero_cons (Z : Finset α) (rest : List (Finset α)) :
    upperUnion (Z :: rest) 0 = Z ∪ upperUnion rest 0 := by
  simp [upperUnion]

theorem upperUnion_succ_cons (Z : Finset α) (rest : List (Finset α)) (k : ℕ) :
    upperUnion (Z :: rest) (k + 1) = upperUnion rest k := by
  simp [upperUnion]

/-- Dropping `k` layers shifts `upperUnion` to index `0`. -/
theorem upperUnion_drop (layers : List (Finset α)) (k : ℕ) :
    upperUnion (layers.drop k) 0 = upperUnion layers k := by
  simp [upperUnion]

/-- Membership characterization for `upperUnion`. -/
theorem mem_upperUnion_iff {layers : List (Finset α)} {k : ℕ} {e : α} :
    e ∈ upperUnion layers k ↔ ∃ j : Fin layers.length, k ≤ j.1 ∧ e ∈ layers[j] := by
  induction layers generalizing k with
  | nil => simp [upperUnion]
  | cons Z rest ih =>
    cases k with
    | zero =>
      rw [upperUnion_zero_cons, Finset.mem_union, ih]
      constructor
      · rintro (heZ | ⟨j, _, hej⟩)
        · exact ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_le _, heZ⟩
        · exact ⟨j.succ, Nat.zero_le _, hej⟩
      · rintro ⟨j, _, hej⟩
        cases j using Fin.cases with
        | zero => exact Or.inl hej
        | succ j' => exact Or.inr ⟨j', Nat.zero_le _, hej⟩
    | succ k' =>
      rw [upperUnion_succ_cons, ih]
      constructor
      · rintro ⟨j, hj, hej⟩
        exact ⟨j.succ, Nat.succ_le_succ hj, hej⟩
      · rintro ⟨j, hj, hej⟩
        cases j using Fin.cases with
        | zero => exact absurd hj (Nat.not_succ_le_zero k')
        | succ j' => exact ⟨j', Nat.le_of_succ_le_succ hj, hej⟩

/-- `upperUnion layers k` is antimonotone in `k`. -/
theorem upperUnion_anti {layers : List (Finset α)} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    upperUnion layers k₂ ⊆ upperUnion layers k₁ := by
  intro e he
  rw [mem_upperUnion_iff] at he ⊢
  obtain ⟨j, hj, hej⟩ := he
  exact ⟨j, h.trans hj, hej⟩

/-- Recursive step for `upperUnion`: `upperUnion layers k = layers[k] ∪ upperUnion layers (k + 1)`
for `k < layers.length`. -/
theorem upperUnion_eq_getElem_union_succ {layers : List (Finset α)} {k : ℕ}
    (hk : k < layers.length) :
    upperUnion layers k = layers[k] ∪ upperUnion layers (k + 1) := by
  ext e
  simp only [mem_upperUnion_iff, Finset.mem_union]
  constructor
  · rintro ⟨j, hj, hej⟩
    by_cases hjk : j.1 = k
    · left
      subst hjk
      exact hej
    · right
      exact ⟨j, by omega, hej⟩
  · rintro (hek | ⟨j, hj, hej⟩)
    · exact ⟨⟨k, hk⟩, le_rfl, hek⟩
    · exact ⟨j, by omega, hej⟩

/-- Exact iteration count of `layerDecompAux`: counts how many peeling steps are performed before
reaching `R = ∅` or failing. -/
def layerDecompIters (S : Finset (Finset α)) (τ : ℕ) : ℕ → Finset α → ℕ
  | 0, _ => 0
  | fuel + 1, R =>
    if R = ∅ then 0
    else
      let Z := sncElements S τ R
      if Z.Nonempty then
        1 + layerDecompIters S τ fuel (R \ Z)
      else
        1

/-- Specification predicate for a valid layer decomposition `Z₁, ..., Z_L` of `(X, S)`
(Definition 2.6, `def1223-1`, `main.tex:184-186`). -/
structure IsLayerDecomp (G : SetSystem α) (τ : ℕ) (layers : List (Finset α)) : Prop where
  /-- The layers cover `G.ground`. -/
  union_eq : upperUnion layers 0 = G.ground
  /-- Distinct layers are pairwise disjoint. -/
  pairwise_disjoint : layers.Pairwise Disjoint
  /-- Every layer is nonempty. -/
  nonempty : ∀ k (hk : k < layers.length), layers[k].Nonempty
  /-- Layer `k` is the exact set of `τ`-SNC elements in `⋃_{j ≥ k} Z_j`. -/
  layer_eq_snc : ∀ k (hk : k < layers.length),
    layers[k] = sncElements G.sets τ (upperUnion layers k)

private theorem layerDecompAux_spec (S : Finset (Finset α)) (τ : ℕ) :
    ∀ (fuel : ℕ) (R : Finset α) (_hfuel : R.card ≤ fuel),
      (∀ X' ⊆ R, X'.Nonempty → ∃ e ∈ X', IsTauSNCElement S τ X' e) →
      ∃ layers : List (Finset α),
        layerDecompAux S τ fuel R = some layers ∧
        layerDecompIters S τ fuel R = layers.length ∧
        upperUnion layers 0 = R ∧
        layers.Pairwise Disjoint ∧
        (∀ k (hk : k < layers.length), layers[k].Nonempty) ∧
        (∀ k (hk : k < layers.length), layers[k] = sncElements S τ (upperUnion layers k)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro R hfuel _
    have hR : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
    refine ⟨[], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [layerDecompAux, layerDecompIters, hR]
  | succ fuel ih =>
    intro R hfuel hsnc
    by_cases hR : R = ∅
    · refine ⟨[], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [layerDecompAux, layerDecompIters, hR]
    · have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR
      obtain ⟨e₀, _, he₀SNC⟩ := hsnc R Finset.Subset.rfl hRne
      let Z := sncElements S τ R
      have hZne : Z.Nonempty := ⟨e₀, mem_sncElements_iff.mpr he₀SNC⟩
      have hZsub : Z ⊆ R := sncElements_subset S τ R
      have hcard' : (R \ Z).card ≤ fuel := by
        have hlt : (R \ Z).card < R.card := by
          rw [Finset.card_sdiff_of_subset hZsub]
          have hpos : 0 < Z.card := Finset.card_pos.mpr hZne
          have hle : Z.card ≤ R.card := Finset.card_le_card hZsub
          omega
        omega
      have hsnc' : ∀ X' ⊆ R \ Z, X'.Nonempty → ∃ e ∈ X', IsTauSNCElement S τ X' e :=
        fun X' hX' hne => hsnc X' (hX'.trans Finset.sdiff_subset) hne
      obtain ⟨rest, hrest_eq, hrest_iters, hrest_union, hrest_pw, hrest_ne, hrest_snc⟩ :=
        ih (R \ Z) hcard' hsnc'
      refine ⟨Z :: rest, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [layerDecompAux, hR, Z, hZne, hrest_eq]
      · simp only [layerDecompIters, hR, ↓reduceIte, Z, hZne, hrest_iters, List.length_cons]
        omega
      · rw [upperUnion_zero_cons, hrest_union, Finset.union_sdiff_of_subset hZsub]
      · refine List.pairwise_cons.mpr ⟨?_, hrest_pw⟩
        intro W hW
        rw [Finset.disjoint_left]
        intro x hxZ hxW
        have hxU : x ∈ upperUnion rest 0 := by
          obtain ⟨j, hj⟩ := List.getElem_of_mem hW
          exact mem_upperUnion_iff.mpr ⟨⟨j, hj.1⟩, Nat.zero_le _, hj.2 ▸ hxW⟩
        rw [hrest_union] at hxU
        exact (Finset.mem_sdiff.mp hxU).2 hxZ
      · intro k hk
        cases k with
        | zero => exact hZne
        | succ k' => exact hrest_ne k' (Nat.lt_of_succ_lt_succ hk)
      · intro k hk
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero]
          rw [upperUnion_zero_cons, hrest_union, Finset.union_sdiff_of_subset hZsub]
        | succ k' =>
          simp only [List.getElem_cons_succ, upperUnion_succ_cons]
          exact hrest_snc k' (Nat.lt_of_succ_lt_succ hk)

private theorem hasTauSNC_of_layerDecompAux_eq_some (S : Finset (Finset α)) (τ : ℕ) :
    ∀ (fuel : ℕ) (R : Finset α) (layers : List (Finset α)),
      layerDecompAux S τ fuel R = some layers →
      ∀ X' ⊆ R, X'.Nonempty → ∃ e ∈ X', IsTauSNCElement S τ X' e := by
  intro fuel
  induction fuel with
  | zero =>
    intro R layers hEq X' hX' hne
    unfold layerDecompAux at hEq
    by_cases hR : R = ∅
    · subst hR
      obtain ⟨e, he⟩ := hne
      exact absurd (hX' he) (Finset.notMem_empty e)
    · simp [hR] at hEq
  | succ fuel ih =>
    intro R layers hEq X' hX' hne
    unfold layerDecompAux at hEq
    by_cases hR : R = ∅
    · subst hR
      obtain ⟨e, he⟩ := hne
      exact absurd (hX' he) (Finset.notMem_empty e)
    · simp only [hR, ↓reduceIte] at hEq
      by_cases hZne : (sncElements S τ R).Nonempty
      · simp only [hZne, ↓reduceIte] at hEq
        cases hEq' : layerDecompAux S τ fuel (R \ sncElements S τ R) with
        | none => simp [hEq'] at hEq
        | some rest =>
          by_cases hmeet : (X' ∩ sncElements S τ R).Nonempty
          · obtain ⟨e, he⟩ := hmeet
            rw [Finset.mem_inter] at he
            have heSNC := mem_sncElements_iff.mp he.2
            exact ⟨e, he.1, heSNC.mono Finset.Subset.rfl hX' he.1⟩
          · have hX'sub : X' ⊆ R \ sncElements S τ R := by
              intro x hx
              rw [Finset.mem_sdiff]
              refine ⟨hX' hx, fun hxZ => hmeet ⟨x, Finset.mem_inter.mpr ⟨hx, hxZ⟩⟩⟩
            exact ih (R \ sncElements S τ R) rest hEq' X' hX'sub hne
      · simp [hZne] at hEq

/-- Canonical layer decomposition `Z₁, ..., Z_L` of `(X, S)` (`def1223-1`, `main.tex:184-186`). -/
def layerDecomp (G : SetSystem α) (τ : ℕ) : List (Finset α) :=
  (layerDecompAlg G τ).getD []

/-- The layer depth `L` of `(X, S)` (`def1223-1`, `main.tex:184-186`). -/
def layerDepth (G : SetSystem α) (τ : ℕ) : ℕ :=
  (layerDecomp G τ).length

/-- `layerDepth G τ` equals `(layerDecomp G τ).length`. -/
theorem layerDepth_eq_length (G : SetSystem α) (τ : ℕ) :
    layerDepth G τ = (layerDecomp G τ).length := by
  unfold layerDepth
  rfl

/-- The layer level `L(e)` (0-indexed) of an element `e` in a layer decomposition `layers`,
returning `layers.length` if `e` does not appear in any layer (`main.tex:191`). -/
def layerLevel (layers : List (Finset α)) (e : α) : ℕ :=
  layers.findIdx fun Z => decide (e ∈ Z)

/-- **Lemma 2.7 (`lem1`, `main.tex:188-190`)**: `layerDecompAlg` tests whether `(X, S)` has the
`τ`-SNC property, outputs its exact layer decomposition `Z₁, ..., Z_L` (Definition 2.6,
`def1223-1`) in exactly `L` peeling iterations, and checks at most `n ^ (τ + 2)` parallel tasks
per iteration (`n^{O(τ)}` machines). -/
theorem lemma_lem1_layerDecompAlg (G : SetSystem α) (τ : ℕ) :
    ((layerDecompAlg G τ).isSome ↔ G.HasTauSNC τ) ∧
    (G.HasTauSNC τ →
      let layers := layerDecomp G τ
      layerDecompAlg G τ = some layers ∧
      layerDecompIters G.sets τ G.ground.card G.ground = layers.length ∧
      IsLayerDecomp G τ layers ∧
      (∀ k, k < layers.length →
        (sncTestTasks (upperUnion layers k) τ).card ≤ G.ground.card ^ (τ + 2))) := by
  constructor
  · constructor
    · intro hsome
      rw [G.hasTauSNC_iff]
      cases hEq : layerDecompAlg G τ with
      | none => simp [hEq] at hsome
      | some layers =>
        exact hasTauSNC_of_layerDecompAux_eq_some G.sets τ G.ground.card G.ground layers hEq
    · intro hsnc
      obtain ⟨layers, hEq, _, _, _, _, _⟩ :=
        layerDecompAux_spec G.sets τ G.ground.card G.ground le_rfl (G.hasTauSNC_iff τ |>.mp hsnc)
      simp [layerDecompAlg, hEq]
  · intro hsnc
    obtain ⟨layers, hEq, hiters, hunion, hpw, hne, hsnc_eq⟩ :=
      layerDecompAux_spec G.sets τ G.ground.card G.ground le_rfl (G.hasTauSNC_iff τ |>.mp hsnc)
    have hld : layerDecomp G τ = layers := by simp [layerDecomp, layerDecompAlg, hEq]
    refine ⟨by rw [hld]; exact hEq, by rw [hld]; exact hiters,
      by rw [hld]; exact ⟨hunion, hpw, hne, hsnc_eq⟩, ?_⟩
    intro k _
    rw [hld] at *
    have hsub : upperUnion layers k ⊆ G.ground := by
      rw [← hunion]
      exact upperUnion_anti (Nat.zero_le k)
    exact (card_sncTestTasks_le (upperUnion layers k) τ).trans
      (Nat.pow_le_pow_left (Finset.card_le_card hsub) _)

/-- The canonical `layerDecomp G τ` satisfies `IsLayerDecomp` whenever `G.HasTauSNC τ`. -/
theorem isLayerDecomp_layerDecomp {G : SetSystem α} {τ : ℕ} (hsnc : G.HasTauSNC τ) :
    IsLayerDecomp G τ (layerDecomp G τ) :=
  ((lemma_lem1_layerDecompAlg G τ).2 hsnc).2.2.1

/-- Every element in layer `k` is a `τ`-SNC element of `upperUnion (layerDecomp G τ) k`. -/
theorem isTauSNCElement_of_mem_layerDecomp {G : SetSystem α} {τ : ℕ} (hsnc : G.HasTauSNC τ)
    {k : ℕ} (hk : k < (layerDecomp G τ).length) {e : α} (he : e ∈ (layerDecomp G τ)[k]) :
    IsTauSNCElement G.sets τ (upperUnion (layerDecomp G τ) k) e := by
  have heq := (isLayerDecomp_layerDecomp hsnc).layer_eq_snc k hk
  rw [heq] at he
  exact mem_sncElements_iff.mp he

/-- Pairwise disjointness implies `layerLevel layers e = k` whenever `e ∈ layers[k]`. -/
theorem layerLevel_eq_of_mem {layers : List (Finset α)} (hpw : layers.Pairwise Disjoint)
    {k : ℕ} (hk : k < layers.length) {e : α} (he : e ∈ layers[k]) :
    layerLevel layers e = k := by
  unfold layerLevel
  induction layers generalizing k with
  | nil => simp at hk
  | cons Z rest ih =>
    rw [List.pairwise_cons] at hpw
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at he
      simp [List.findIdx_cons, he]
    | succ k' =>
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      simp only [List.getElem_cons_succ] at he
      have hnotZ : e ∉ Z := by
        intro heZ
        have hdisj : Disjoint Z rest[k'] := hpw.1 rest[k'] (List.getElem_mem hk')
        exact Finset.disjoint_left.mp hdisj heZ he
      simp only [List.findIdx_cons, decide_eq_false hnotZ]
      exact congrArg Nat.succ (ih hpw.2 hk' he)

/-- For any element `e ∈ upperUnion layers k`, `k ≤ layerLevel layers e < layers.length` and
`e ∈ layers[layerLevel layers e]`. -/
theorem layerLevel_spec_of_mem_upperUnion {layers : List (Finset α)}
    (hpw : layers.Pairwise Disjoint) {k : ℕ} {e : α} (he : e ∈ upperUnion layers k) :
    ∃ hlt : layerLevel layers e < layers.length,
      k ≤ layerLevel layers e ∧ e ∈ layers[layerLevel layers e] := by
  obtain ⟨j, hj, hej⟩ := mem_upperUnion_iff.mp he
  have hEq : layerLevel layers e = j.1 := layerLevel_eq_of_mem hpw j.2 hej
  refine ⟨hEq ▸ j.2, hEq ▸ hj, ?_⟩
  simpa [hEq] using hej

/-- The layer depth is at most `|G.ground|`. -/
theorem layerDepth_le_card {G : SetSystem α} {τ : ℕ} (hsnc : G.HasTauSNC τ) :
    layerDepth G τ ≤ G.ground.card := by
  have hspec := isLayerDecomp_layerDecomp hsnc
  let layers := layerDecomp G τ
  have hle : ∀ l : List (Finset α), l.Pairwise Disjoint →
      (∀ k (hk : k < l.length), l[k].Nonempty) → l.length ≤ (upperUnion l 0).card := by
    intro l
    induction l with
    | nil => simp
    | cons Z rest ih =>
      intro hpw' hne'
      rw [List.pairwise_cons] at hpw'
      have hdisj : Disjoint Z (upperUnion rest 0) := by
        rw [Finset.disjoint_left]
        intro x hxZ hxU
        obtain ⟨j, _, hxj⟩ := mem_upperUnion_iff.mp hxU
        exact Finset.disjoint_left.mp (hpw'.1 rest[j] (List.getElem_mem _)) hxZ hxj
      rw [upperUnion_zero_cons, Finset.card_union_of_disjoint hdisj, List.length_cons]
      have h1 : 1 ≤ Z.card := Finset.one_le_card.mpr (hne' 0 (Nat.zero_lt_succ _))
      have h2 : rest.length ≤ (upperUnion rest 0).card :=
        ih hpw'.2 fun k hk => hne' (k + 1) (Nat.succ_lt_succ hk)
      omega
  calc layerDepth G τ = layers.length := rfl
    _ ≤ (upperUnion layers 0).card := hle layers hspec.pairwise_disjoint hspec.nonempty
    _ = G.ground.card := by rw [hspec.union_eq]

/-- Monotonicity of `upperUnion` across sub-instances: after `k` peeling steps, the remaining
elements of a sub-instance `G₂` are a subset of the remaining elements of `G₁`. -/
theorem upperUnion_subinstance_subset {G₁ G₂ : SetSystem α} {τ : ℕ}
    (hX : G₂.ground ⊆ G₁.ground) (hS : G₂.sets ⊆ G₁.sets) (hsnc₁ : G₁.HasTauSNC τ) :
    ∀ k : ℕ, upperUnion (layerDecomp G₂ τ) k ⊆ upperUnion (layerDecomp G₁ τ) k := by
  have hsnc₂ : G₂.HasTauSNC τ := hsnc₁.subinstance hX hS
  have h1 := isLayerDecomp_layerDecomp hsnc₁
  have h2 := isLayerDecomp_layerDecomp hsnc₂
  intro k
  induction k with
  | zero =>
    rw [h1.union_eq, h2.union_eq]
    exact hX
  | succ k ih =>
    intro e he
    have hek : e ∈ upperUnion (layerDecomp G₂ τ) k := upperUnion_anti (Nat.le_succ k) he
    have he1k : e ∈ upperUnion (layerDecomp G₁ τ) k := ih hek
    by_cases hk1 : k < (layerDecomp G₁ τ).length
    · rw [upperUnion_eq_getElem_union_succ hk1, Finset.mem_union] at he1k
      rcases he1k with heLayer | heSucc
      · exfalso
        have hSNC1 : IsTauSNCElement G₁.sets τ (upperUnion (layerDecomp G₁ τ) k) e :=
          isTauSNCElement_of_mem_layerDecomp hsnc₁ hk1 heLayer
        have hSNC2 : IsTauSNCElement G₂.sets τ (upperUnion (layerDecomp G₂ τ) k) e :=
          hSNC1.mono hS ih hek
        have hk2 : k < (layerDecomp G₂ τ).length := by
          obtain ⟨j, hj, _⟩ := mem_upperUnion_iff.mp he
          omega
        have heLayer2 : e ∈ (layerDecomp G₂ τ)[k] := by
          rw [h2.layer_eq_snc k hk2]
          exact mem_sncElements_iff.mpr hSNC2
        obtain ⟨j, hj, hej⟩ := mem_upperUnion_iff.mp he
        have hdisj : Disjoint (layerDecomp G₂ τ)[k] (layerDecomp G₂ τ)[j] :=
          List.pairwise_iff_getElem.mp h2.pairwise_disjoint k j.1 hk2 j.2 (by omega)
        exact Finset.disjoint_left.mp hdisj heLayer2 hej
      · exact heSucc
    · exfalso
      obtain ⟨j, hj, _⟩ := mem_upperUnion_iff.mp he1k
      omega

/-- Layer depth is monotone under passing to sub-instances (`L(G') ≤ L(G)`, used in Theorem 3.4,
`main.tex:590`). -/
theorem layerDepth_subinstance_le {G₁ G₂ : SetSystem α} {τ : ℕ}
    (hX : G₂.ground ⊆ G₁.ground) (hS : G₂.sets ⊆ G₁.sets) (hsnc₁ : G₁.HasTauSNC τ) :
    layerDepth G₂ τ ≤ layerDepth G₁ τ := by
  by_contra hlt
  push Not at hlt
  have hsnc₂ : G₂.HasTauSNC τ := hsnc₁.subinstance hX hS
  have h2 := isLayerDecomp_layerDecomp hsnc₂
  have hne : (layerDecomp G₂ τ)[layerDepth G₁ τ].Nonempty := h2.nonempty (layerDepth G₁ τ) hlt
  obtain ⟨e, he⟩ := hne
  have heU2 : e ∈ upperUnion (layerDecomp G₂ τ) (layerDepth G₁ τ) :=
    mem_upperUnion_iff.mpr ⟨⟨layerDepth G₁ τ, hlt⟩, le_rfl, he⟩
  have heU1 : e ∈ upperUnion (layerDecomp G₁ τ) (layerDepth G₁ τ) :=
    upperUnion_subinstance_subset hX hS hsnc₁ (layerDepth G₁ τ) heU2
  obtain ⟨j, hj, _⟩ := mem_upperUnion_iff.mp heU1
  exact absurd hj (not_le.mpr j.2)

end LayerDecomposition

section IntervalCoverAndExample

/-- A finite set `S` is an interval on a linearly ordered ground set `X` if it is order-convex
with respect to `X` (`main.tex:126, 178-180`). -/
def IsInterval {α : Type*} [LinearOrder α] (X S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ X, x ≤ y → y ≤ z → y ∈ S

/-- **Remark 2.5 (`main.tex:178-180`)**: Every interval cover set system has the `1`-SNC
property. -/
theorem intervalCover_hasOneSNC {α : Type*} [LinearOrder α] (G : SetSystem α)
    (hint : ∀ S ∈ G.sets, IsInterval G.ground S) :
    G.HasTauSNC 1 := by
  rw [G.hasTauSNC_iff]
  intro X' hX' hne
  let p := X'.min' hne
  have hpX' : p ∈ X' := Finset.min'_mem X' hne
  refine ⟨p, hpX', isTauSNCElement_iff.mpr ⟨hpX', fun S' hS' => ?_⟩⟩
  rw [isTauCollapsible_iff]
  by_cases hrn : (restrictedNeighborhood p X' S').Nonempty
  · let q := (restrictedNeighborhood p X' S').max' hrn
    have hqRN : q ∈ restrictedNeighborhood p X' S' := Finset.max'_mem _ hrn
    obtain ⟨_, Smax, hSmaxS', hpSmax, hqSmax⟩ := mem_restrictedNeighborhood_iff.mp hqRN
    have hSmaxG : Smax ∈ G.sets := (mem_neighborhood_iff.mp (hS' hSmaxS')).1
    refine ⟨{Smax}, isBaseGroupSet_iff.mpr
      ⟨Finset.singleton_subset_iff.mpr (mem_neighborhood_iff.mpr ⟨hSmaxS', hpSmax⟩),
       by simp, ?_⟩⟩
    intro y hyRN
    rw [coverUnion_singleton]
    have hyX' : y ∈ X' := (mem_restrictedNeighborhood_iff.mp hyRN).1
    have hpy : p ≤ y := Finset.min'_le X' y hyX'
    have hyq : y ≤ q := Finset.le_max' _ y hyRN
    exact hint Smax hSmaxG p hpSmax q hqSmax y (hX' hyX') hpy hyq
  · rw [Finset.not_nonempty_iff_eq_empty] at hrn
    exact ⟨∅, isBaseGroupSet_iff.mpr ⟨Finset.empty_subset _, by simp, by simp [hrn]⟩⟩

/-- The 10-point ground set `X = {1, ..., 10}` of Figure 1 / Example 2.3 (`fig0112-1`,
`eg0112-2`, `main.tex:128-169`). -/
def fig1Ground : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}

/-- The 16 interval sets `S₁, ..., S₁₆` of Figure 1 (`fig0112-1`, `main.tex:135-153`), indexed
by `Fin 16` (0-indexed so `fig1Interval i` is `S_{i+1}`). -/
def fig1Interval (i : Fin 16) : Finset ℕ :=
  match i.1 with
  | 0 => {1, 2, 3}
  | 1 => {4, 5}
  | 2 => {6, 7}
  | 3 => {8}
  | 4 => {9, 10}
  | 5 => {1}
  | 6 => {2, 3, 4}
  | 7 => {5}
  | 8 => {6}
  | 9 => {7, 8, 9, 10}
  | 10 => {1, 2}
  | 11 => {3, 4, 5, 6, 7}
  | 12 => {8, 9}
  | 13 => {10}
  | 14 => {3, 4, 5}
  | 15 => {7, 8}
  | _ => ∅

/-- The interval cover set system of Figure 1 (`fig0112-1`, `main.tex:128-157`). -/
def fig1System : SetSystem ℕ where
  ground := fig1Ground
  sets := Finset.univ.image fig1Interval

/-- Figure 1 has 10 ground elements. -/
theorem fig1System_ground_card : fig1System.ground.card = 10 := by
  decide

/-- Figure 1 has at least 2 distinct sets. -/
theorem fig1System_sets_card_ge_two : 2 ≤ fig1System.sets.card := by
  have hsub : ({fig1Interval 0, fig1Interval 1} : Finset (Finset ℕ)) ⊆ fig1System.sets := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl <;> exact Finset.mem_image_of_mem fig1Interval (Finset.mem_univ _)
  have h2 : ({fig1Interval 0, fig1Interval 1} : Finset (Finset ℕ)).card = 2 := by decide
  exact h2 ▸ Finset.card_le_card hsub

/-- Every set in Figure 1 is an interval on `{1, ..., 10}`, hence `fig1System` has the `1`-SNC
property. -/
theorem fig1System_hasOneSNC : fig1System.HasTauSNC 1 := by
  apply intervalCover_hasOneSNC
  intro S hS
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
  fin_cases i <;> intro x hx z hz y hy hxy hyz <;>
    simp_all [fig1Interval, fig1System, fig1Ground] <;> omega

/-- `fig1System` is coverable. -/
theorem fig1System_coverable : fig1System.Coverable := by
  rw [fig1System.coverable_iff]
  intro e he
  rw [mem_coverUnion_iff]
  simp only [fig1System, Finset.mem_image, Finset.mem_univ, true_and]
  simp only [fig1System, fig1Ground, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fig1Interval 0, ⟨0, rfl⟩, by decide⟩
  · exact ⟨fig1Interval 0, ⟨0, rfl⟩, by decide⟩
  · exact ⟨fig1Interval 0, ⟨0, rfl⟩, by decide⟩
  · exact ⟨fig1Interval 1, ⟨1, rfl⟩, by decide⟩
  · exact ⟨fig1Interval 1, ⟨1, rfl⟩, by decide⟩
  · exact ⟨fig1Interval 2, ⟨2, rfl⟩, by decide⟩
  · exact ⟨fig1Interval 2, ⟨2, rfl⟩, by decide⟩
  · exact ⟨fig1Interval 3, ⟨3, rfl⟩, by decide⟩
  · exact ⟨fig1Interval 4, ⟨4, rfl⟩, by decide⟩
  · exact ⟨fig1Interval 4, ⟨4, rfl⟩, by decide⟩

/-- **Example 2.3 (`eg0112-2`, `main.tex:167-169`)**: for `X' = {2, 3, 5, 7, 8}` and
`S' = {S₂, S₃, S₈, S₁₂, S₁₄, S₁₆}`, we have `N_{S'}(7) = {S₃, S₁₂, S₁₆}`,
`RN(7, X', S') = {3, 5, 7, 8}`, `{S₁₂, S₁₆}` is a `2`-base group set of `7`, and
`RN(7, X', S')` is not `1`-collapsible. -/
theorem fig1_eg0112_2_verified :
    let X' : Finset ℕ := {2, 3, 5, 7, 8}
    let S' : Finset (Finset ℕ) :=
      {fig1Interval 1, fig1Interval 2, fig1Interval 7,
       fig1Interval 11, fig1Interval 13, fig1Interval 15}
    neighborhood S' 7 = {fig1Interval 2, fig1Interval 11, fig1Interval 15} ∧
    restrictedNeighborhood 7 X' S' = {3, 5, 7, 8} ∧
    IsBaseGroupSet 2 7 X' S' {fig1Interval 11, fig1Interval 15} ∧
    ¬ IsTauCollapsible 1 7 X' S' := by
  dsimp only
  have hN : neighborhood
      ({fig1Interval 1, fig1Interval 2, fig1Interval 7,
        fig1Interval 11, fig1Interval 13, fig1Interval 15} : Finset (Finset ℕ)) 7 =
      {fig1Interval 2, fig1Interval 11, fig1Interval 15} := by
    ext S
    simp only [mem_neighborhood_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hS, h7⟩
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [fig1Interval] at h7
      · exact Or.inl rfl
      · simp [fig1Interval] at h7
      · exact Or.inr (Or.inl rfl)
      · simp [fig1Interval] at h7
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by decide⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by decide⟩
  have hRN : restrictedNeighborhood 7 {2, 3, 5, 7, 8}
      {fig1Interval 1, fig1Interval 2, fig1Interval 7,
       fig1Interval 11, fig1Interval 13, fig1Interval 15} = {3, 5, 7, 8} := by
    ext x
    simp only [mem_restrictedNeighborhood_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, S, hS, h7, hxS⟩
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [fig1Interval] at h7 hxS <;> omega
    · intro hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨by decide, fig1Interval 11, by decide, by decide, by decide⟩
      · exact ⟨by decide, fig1Interval 11, by decide, by decide, by decide⟩
      · exact ⟨by decide, fig1Interval 2, by decide, by decide, by decide⟩
      · exact ⟨by decide, fig1Interval 15, by decide, by decide, by decide⟩
  refine ⟨hN, hRN, ?_, ?_⟩
  · rw [isBaseGroupSet_iff, hN, hRN]
    refine ⟨by intro S hS; simp_all, by decide, ?_⟩
    intro x hx
    rw [mem_coverUnion_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨fig1Interval 11, by simp, by decide⟩
    · exact ⟨fig1Interval 11, by simp, by decide⟩
    · exact ⟨fig1Interval 11, by simp, by decide⟩
    · exact ⟨fig1Interval 15, by simp, by decide⟩
  · rw [isTauCollapsible_iff]
    rintro ⟨B, hB⟩
    obtain ⟨hBsub, hBcard, hBcov⟩ := isBaseGroupSet_iff.mp hB
    rw [hN] at hBsub
    rw [hRN] at hBcov
    have h3 : 3 ∈ coverUnion B := hBcov (by decide)
    have h8 : 8 ∈ coverUnion B := hBcov (by decide)
    obtain ⟨S₃, hS₃B, h3S₃⟩ := mem_coverUnion_iff.mp h3
    obtain ⟨S₈, hS₈B, h8S₈⟩ := mem_coverUnion_iff.mp h8
    have hS₃eq : S₃ = fig1Interval 11 := by
      have hmem := hBsub hS₃B
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> simp [fig1Interval] at h3S₃ ⊢
    have hS₈eq : S₈ = fig1Interval 15 := by
      have hmem := hBsub hS₈B
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> simp [fig1Interval] at h8S₈ ⊢
    subst hS₃eq hS₈eq
    have hne : fig1Interval 11 ≠ fig1Interval 15 := by decide
    have h2 : 2 ≤ B.card := by
      calc 2 = ({fig1Interval 11, fig1Interval 15} : Finset (Finset ℕ)).card := by
            rw [Finset.card_pair hne]
        _ ≤ B.card := Finset.card_le_card (by
            intro T hT
            rcases Finset.mem_insert.mp hT with rfl | hT
            · exact hS₃B
            · rw [Finset.mem_singleton.mp hT]
              exact hS₈B)
    omega

end IntervalCoverAndExample

end Papers.arxiv_2202_03872
