module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ponniah, "Compress-Forward Schemes
   for General Networks", arXiv:2209.10017 (v1), https://arxiv.org/abs/2209.10017. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10017.EntropyIdentities

/-!
# Compactification of Layerings to Ordered Relay Partitions

This module extracts the nonempty layers of a `Layering d` into a canonical
`InformationTheory.OrderedRelayPartition d` and proves that deleting empty intermediate layers
never decreases the compress-forward compression-rate upper bound.

## Main declarations

- `Papers.arxiv_2209_10017.Layering.nonemptyLayerIndices`,
  `Papers.arxiv_2209_10017.Layering.nonemptyLayerIndices_nonempty`,
  `Papers.arxiv_2209_10017.Layering.toOrderedRelayPartition`: extraction of nonempty layers into
  an ordered relay partition.
- `Papers.arxiv_2209_10017.layerRateBound_le_orderedPartitionRateBound`,
  `Papers.arxiv_2209_10017.layerRateRegion_subset_orderedPartitionRateRegion`: monotonicity of
  compression-rate upper bounds and inclusion of rate regions under compactification.

## Source correspondence

In `arXiv:2209.10017`:
- `layerings.tex:19-31`, `85-92` (`\label{compdecomp3}`): `Layering.toOrderedRelayPartition`,
  `layerRateBound_le_orderedPartitionRateBound`,
  `layerRateRegion_subset_orderedPartitionRateRegion`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2209_10017

open InformationTheory

/-! ### Compactification of layerings to ordered relay partitions -/

section Compactification

/-- Finset of indices `l : Fin L.numLayers` whose layer `L.layers l` is nonempty. -/
def Layering.nonemptyLayerIndices {d : ℕ} (L : Layering d) : Finset (Fin L.numLayers) :=
  Finset.univ.filter fun l ↦ (L.layers l).Nonempty

/-- Definitional unfolding of `Layering.nonemptyLayerIndices`. -/
lemma Layering.nonemptyLayerIndices_def {d : ℕ} (L : Layering d) :
    L.nonemptyLayerIndices = Finset.univ.filter fun l ↦ (L.layers l).Nonempty := by rfl

/-- Membership characterization for `Layering.nonemptyLayerIndices`. -/
@[simp] theorem Layering.mem_nonemptyLayerIndices_iff {d : ℕ} (L : Layering d)
    {l : Fin L.numLayers} : l ∈ L.nonemptyLayerIndices ↔ (L.layers l).Nonempty := by
  simp [Layering.nonemptyLayerIndices_def]

/-- Every `Layering d` has at least one nonempty layer, witnessed by its top layer. -/
theorem Layering.nonemptyLayerIndices_nonempty {d : ℕ} (L : Layering d) :
    L.nonemptyLayerIndices.Nonempty :=
  ⟨⟨L.numLayers - 1, Nat.sub_lt L.numLayers_pos zero_lt_one⟩,
    L.mem_nonemptyLayerIndices_iff.mpr L.last_nonempty⟩

/-- Ordered relay partition obtained from `L : Layering d` by retaining only the nonempty layers
in strictly increasing order. -/
def Layering.toOrderedRelayPartition {d : ℕ} (L : Layering d) : OrderedRelayPartition d where
  numStages := L.nonemptyLayerIndices.card
  numStages_pos := Finset.card_pos.mpr L.nonemptyLayerIndices_nonempty
  parts := fun r ↦ L.layers (L.nonemptyLayerIndices.orderIsoOfFin rfl r).1
  subset_relay := fun _ ↦ L.subset_relay _
  parts_nonempty := fun r ↦
    L.mem_nonemptyLayerIndices_iff.mp (L.nonemptyLayerIndices.orderIsoOfFin rfl r).2
  pairwiseDisjoint := fun r q hrq ↦
    L.pairwiseDisjoint _ _ fun h ↦
      hrq ((L.nonemptyLayerIndices.orderIsoOfFin rfl).injective (Subtype.ext h))
  biUnion_eq := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨r, hr⟩ ↦ L.subset_relay _ hr, fun hrel ↦ ?_⟩
    obtain ⟨l, hl⟩ := L.exists_mem_layers hrel
    have hmem : l ∈ L.nonemptyLayerIndices := L.mem_nonemptyLayerIndices_iff.mpr ⟨i, hl⟩
    refine ⟨(L.nonemptyLayerIndices.orderIsoOfFin rfl).symm ⟨l, hmem⟩, ?_⟩
    simpa only [OrderIso.apply_symm_apply] using hl

/-- Number of stages in `L.toOrderedRelayPartition`. -/
@[simp] theorem Layering.toOrderedRelayPartition_numStages {d : ℕ} (L : Layering d) :
    L.toOrderedRelayPartition.numStages = L.nonemptyLayerIndices.card := by rfl

/-- Stage evaluation in `L.toOrderedRelayPartition`. -/
@[simp] theorem Layering.toOrderedRelayPartition_parts {d : ℕ} (L : Layering d)
    (r : Fin L.toOrderedRelayPartition.numStages) :
    L.toOrderedRelayPartition.parts r =
      L.layers (L.nonemptyLayerIndices.orderIsoOfFin rfl
        (Fin.cast L.toOrderedRelayPartition_numStages r)).1 := by rfl

private lemma Layering.eraseEmptyLayer_ne_last {d : ℕ} (L : Layering d) {k : Fin L.numLayers}
    (hk : L.layers k = ∅) :
    k.val < L.numLayers - 1 := by
  have hlt := k.isLt
  have hne : k ≠ ⟨L.numLayers - 1, Nat.sub_lt L.numLayers_pos zero_lt_one⟩ := by
    intro heq
    obtain ⟨i, hi⟩ := L.last_nonempty
    rw [← heq, hk] at hi
    exact Finset.notMem_empty i hi
  have hval : k.val ≠ L.numLayers - 1 := fun h ↦ hne (Fin.ext h)
  omega

private def Layering.eraseEmptyLayer {d : ℕ} (L : Layering d) {k : Fin L.numLayers}
    (hk : L.layers k = ∅) : Layering d :=
  have hk_lt : k.val < L.numLayers - 1 := L.eraseEmptyLayer_ne_last hk
  have hnum_pos : 0 < L.numLayers - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hk_lt
  let n := L.numLayers - 1
  have hn1 : L.numLayers = n + 1 := (Nat.succ_pred_eq_of_pos L.numLayers_pos).symm
  let k' : Fin (n + 1) := Fin.cast hn1 k
  { numLayers := n
    numLayers_pos := hnum_pos
    layers := fun l ↦ L.layers (Fin.cast hn1.symm (k'.succAbove l))
    subset_relay := fun _ ↦ L.subset_relay _
    pairwiseDisjoint := fun l q hlq ↦
      L.pairwiseDisjoint _ _ fun h ↦
        hlq (Fin.succAbove_right_injective (Fin.cast_injective hn1.symm h))
    biUnion_eq := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun ⟨l, hl⟩ ↦ L.subset_relay _ hl, fun hrel ↦ ?_⟩
      obtain ⟨l₀, hl₀⟩ := L.exists_mem_layers hrel
      have hne : Fin.cast hn1 l₀ ≠ k' := fun h ↦ by
        have h' : l₀ = k := Fin.cast_injective hn1 h
        rw [h', hk] at hl₀
        exact Finset.notMem_empty i hl₀
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne
      refine ⟨l, ?_⟩
      have heq : Fin.cast hn1.symm (k'.succAbove l) = l₀ := by
        ext; change (k'.succAbove l).val = l₀.val; rw [hl]; simp
      rwa [heq]
    last_nonempty := by
      have hlt_cast : k'.val ≤ (⟨n - 1, Nat.sub_lt hnum_pos zero_lt_one⟩ : Fin n).val := by
        dsimp only [k', Fin.val_cast, n]; omega
      have hsucc : (k'.succAbove ⟨n - 1, Nat.sub_lt hnum_pos zero_lt_one⟩).val = n := by
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hlt_cast)]
        simp [n]; omega
      have hcast : Fin.cast hn1.symm (k'.succAbove ⟨n - 1, Nat.sub_lt hnum_pos zero_lt_one⟩) =
          ⟨L.numLayers - 1, Nat.sub_lt L.numLayers_pos zero_lt_one⟩ := by
        ext; exact hsucc
      rw [hcast]
      exact L.last_nonempty }

private lemma Layering.eraseEmptyLayer_numLayers {d : ℕ} (L : Layering d)
    {k : Fin L.numLayers} (hk : L.layers k = ∅) :
    (L.eraseEmptyLayer hk).numLayers = L.numLayers - 1 := rfl

private lemma Layering.eraseEmptyLayer_layerSet {d : ℕ} (L : Layering d)
    {k : Fin L.numLayers} (hk : L.layers k = ∅) (l : ℤ) :
    (L.eraseEmptyLayer hk).layerSet l =
      if l < (k.val : ℤ) then L.layerSet l else L.layerSet (l + 1) := by
  have hk_lt : k.val < L.numLayers - 1 := L.eraseEmptyLayer_ne_last hk
  rw [(L.eraseEmptyLayer hk).layerSet_def]
  have hnum_eq : (L.eraseEmptyLayer hk).numLayers = L.numLayers - 1 := rfl
  simp_rw [hnum_eq]
  split_ifs with h1 h2 h3
  · rw [L.layerSet_def]
    have hlt_L : l.toNat < L.numLayers := by omega
    simp only [h1.1, hlt_L, and_self, ↓reduceDIte]
    change L.layers (Fin.cast _ ((Fin.cast _ k).succAbove ⟨l.toNat, h1.2⟩)) = L.layers ⟨l.toNat, _⟩
    have hlt_succ : (⟨l.toNat, h1.2⟩ : Fin (L.numLayers - 1)).castSucc <
        Fin.cast (Nat.succ_pred_eq_of_pos L.numLayers_pos).symm k := by
      rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_cast]; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt_succ]
    congr 1
  · rw [L.layerSet_def]
    have hlt_L : (l + 1).toNat < L.numLayers := by omega
    have hge0 : 0 ≤ l + 1 := by omega
    simp only [hge0, hlt_L, and_self, ↓reduceDIte]
    change L.layers (Fin.cast _ ((Fin.cast _ k).succAbove ⟨l.toNat, h1.2⟩)) =
      L.layers ⟨(l + 1).toNat, _⟩
    have hle_succ : Fin.cast (Nat.succ_pred_eq_of_pos L.numLayers_pos).symm k ≤
        (⟨l.toNat, h1.2⟩ : Fin (L.numLayers - 1)).castSucc := by
      rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_cast]; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle_succ]
    congr 1; ext; simp; omega
  · have hlt_neg : l < 0 := by omega
    exact (L.layerSet_of_neg hlt_neg).symm
  · have hge_L : (L.numLayers : ℤ) ≤ l + 1 := by omega
    exact (L.layerSet_of_ge hge_L).symm

private lemma Layering.eraseEmptyLayer_activeSet {d : ℕ} (L : Layering d)
    {k : Fin L.numLayers} (hk : L.layers k = ∅) (S : Finset (Fin d)) (l : ℤ) :
    (L.eraseEmptyLayer hk).activeSet S l =
      if l < (k.val : ℤ) then L.activeSet S l else L.activeSet S (l + 1) := by
  rw [(L.eraseEmptyLayer hk).activeSet_def, L.eraseEmptyLayer_layerSet hk l]
  split_ifs <;> exact (L.activeSet_def S _).symm

private lemma Layering.layerSet_at_empty {d : ℕ} (L : Layering d) {k : Fin L.numLayers}
    (hk : L.layers k = ∅) : L.layerSet (k.val : ℤ) = ∅ := by
  rw [L.layerSet_coe, hk]

private lemma Layering.activeSet_at_empty {d : ℕ} (L : Layering d) {k : Fin L.numLayers}
    (hk : L.layers k = ∅) (S : Finset (Fin d)) : L.activeSet S (k.val : ℤ) = ∅ := by
  rw [L.activeSet_def, L.layerSet_at_empty hk, Finset.inter_empty]

private lemma Layering.prefixLayers_at_empty {d : ℕ} (L : Layering d) {k : Fin L.numLayers}
    (hk : L.layers k = ∅) : L.prefixLayers (k.val : ℤ) = L.prefixLayers ((k.val : ℤ) - 1) := by
  ext i
  simp only [L.mem_prefixLayers_iff]
  refine ⟨fun ⟨hrel, hle⟩ ↦ ⟨hrel, ?_⟩, fun ⟨hrel, hle⟩ ↦ ⟨hrel, by omega⟩⟩
  by_contra hgt
  have heq : (L.layerIndex i : ℤ) = k.val := by omega
  have him : i ∈ L.layers k := L.mem_layers_iff.mpr ⟨hrel, by omega⟩
  rw [hk] at him
  exact Finset.notMem_empty i him

private lemma Layering.condSet_at_empty {d : ℕ} (L : Layering d) {k : Fin L.numLayers}
    (hk : L.layers k = ∅) (S : Finset (Fin d)) :
    L.condSet S (k.val : ℤ) = L.prefixLayers ((k.val : ℤ) - 1) := by
  rw [L.condSet_def, L.activeSet_at_empty hk S, Finset.sdiff_empty, L.prefixLayers_at_empty hk]

private lemma Layering.eraseEmptyLayer_prefixLayers {d : ℕ} (L : Layering d)
    {k : Fin L.numLayers} (hk : L.layers k = ∅) (l : ℤ) :
    (L.eraseEmptyLayer hk).prefixLayers l =
      if l < (k.val : ℤ) then L.prefixLayers l else L.prefixLayers (l + 1) := by
  ext i
  rw [(L.eraseEmptyLayer hk).prefixLayers_def, Finset.mem_biUnion]
  split_ifs with hlt
  · rw [L.prefixLayers_def, Finset.mem_biUnion]
    refine ⟨fun ⟨q, hq, hiq⟩ ↦ ?_, fun ⟨q, hq, hiq⟩ ↦ ?_⟩
    · rw [Finset.mem_Icc] at hq
      rw [L.eraseEmptyLayer_layerSet hk q, ite_eq_left_iff.mpr (by omega)] at hiq
      exact ⟨q, Finset.mem_Icc.mpr hq, hiq⟩
    · rw [Finset.mem_Icc] at hq
      refine ⟨q, Finset.mem_Icc.mpr hq, ?_⟩
      rwa [L.eraseEmptyLayer_layerSet hk q, ite_eq_left_iff.mpr (by omega)]
  · rw [L.prefixLayers_def, Finset.mem_biUnion]
    refine ⟨fun ⟨q, hq, hiq⟩ ↦ ?_, fun ⟨q, hq, hiq⟩ ↦ ?_⟩
    · rw [Finset.mem_Icc] at hq
      rw [L.eraseEmptyLayer_layerSet hk q] at hiq
      split_ifs at hiq with hq_lt
      · exact ⟨q, Finset.mem_Icc.mpr ⟨hq.1, by omega⟩, hiq⟩
      · exact ⟨q + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hiq⟩
    · rw [Finset.mem_Icc] at hq
      by_cases hq_lt : q < (k.val : ℤ)
      · refine ⟨q, Finset.mem_Icc.mpr ⟨hq.1, by omega⟩, ?_⟩
        rwa [L.eraseEmptyLayer_layerSet hk q, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hq_lt))]
      · have hq_ne : q ≠ (k.val : ℤ) := by
          intro heq
          rw [heq, L.layerSet_at_empty hk] at hiq
          exact Finset.notMem_empty i hiq
        refine ⟨q - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [L.eraseEmptyLayer_layerSet hk (q - 1), ite_eq_right_iff.mpr (by omega), sub_add_cancel]
        exact hiq

private lemma Layering.eraseEmptyLayer_condSet {d : ℕ} (L : Layering d)
    {k : Fin L.numLayers} (hk : L.layers k = ∅) (S : Finset (Fin d)) (l : ℤ) :
    (L.eraseEmptyLayer hk).condSet S l =
      if l < (k.val : ℤ) then L.condSet S l else L.condSet S (l + 1) := by
  rw [(L.eraseEmptyLayer hk).condSet_def, L.eraseEmptyLayer_prefixLayers hk l,
    L.eraseEmptyLayer_activeSet hk S l]
  split_ifs <;> exact (L.condSet_def S _).symm

private lemma heq_fin_fun {α : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (f₁ : Fin n₁ → α) (f₂ : Fin n₂ → α) (hfg : ∀ r : Fin n₁, f₁ r = f₂ (Fin.cast h r)) :
    HEq f₁ f₂ := by
  subst h
  exact heq_of_eq (funext hfg)

private lemma Layering.eraseEmptyLayer_toOrderedRelayPartition {d : ℕ} (L : Layering d)
    {k : Fin L.numLayers} (hk : L.layers k = ∅) :
    (L.eraseEmptyLayer hk).toOrderedRelayPartition = L.toOrderedRelayPartition := by
  classical
  have hk_lt : k.val < L.numLayers - 1 := L.eraseEmptyLayer_ne_last hk
  let hn1 : L.numLayers = (L.numLayers - 1) + 1 := (Nat.succ_pred_eq_of_pos L.numLayers_pos).symm
  let k' : Fin ((L.numLayers - 1) + 1) := Fin.cast hn1 k
  let f : Fin (L.eraseEmptyLayer hk).numLayers ↪o Fin L.numLayers :=
    ⟨⟨fun l ↦ Fin.cast hn1.symm (k'.succAbove l), fun a b hab ↦
      Fin.succAbove_right_injective (Fin.cast_injective hn1.symm hab)⟩, by
      intro a b
      change (Fin.cast hn1.symm (k'.succAbove a)).val ≤
        (Fin.cast hn1.symm (k'.succAbove b)).val ↔ a.val ≤ b.val
      simp only [Fin.val_cast]
      exact (Fin.strictMono_succAbove k').le_iff_le⟩
  have hlayers_f : ∀ l : Fin (L.eraseEmptyLayer hk).numLayers,
      (L.eraseEmptyLayer hk).layers l = L.layers (f l) := fun _ ↦ rfl
  have hf_mem : ∀ l : Fin (L.eraseEmptyLayer hk).numLayers,
      l ∈ (L.eraseEmptyLayer hk).nonemptyLayerIndices ↔ f l ∈ L.nonemptyLayerIndices := fun l ↦ by
    simp only [Layering.mem_nonemptyLayerIndices_iff, hlayers_f l]
  let e : ↥(L.eraseEmptyLayer hk).nonemptyLayerIndices ≃o ↥L.nonemptyLayerIndices :=
    { toFun := fun l ↦ ⟨f l.1, (hf_mem l.1).mp l.2⟩
      invFun := fun m ↦ by
        have hne : Fin.cast hn1 m.1 ≠ k' := fun h ↦ by
          have hm : m.1 = k := Fin.cast_injective hn1 h
          have hm_ne := L.mem_nonemptyLayerIndices_iff.mp m.2
          rw [hm, hk] at hm_ne
          exact Finset.not_nonempty_empty hm_ne
        let l := Classical.choose (Fin.exists_succAbove_eq hne)
        have hl : k'.succAbove l = Fin.cast hn1 m.1 :=
          Classical.choose_spec (Fin.exists_succAbove_eq hne)
        have hfl : f l = m.1 := by
          change Fin.cast hn1.symm (k'.succAbove l) = m.1
          rw [hl]; ext; simp
        exact ⟨l, (hf_mem l).mpr (hfl ▸ m.2)⟩
      left_inv := fun ⟨l, hl⟩ ↦ by
        dsimp only
        ext1
        have hne : Fin.cast hn1 (f l) ≠ k' := fun h ↦ by
          have hm : f l = k := Fin.cast_injective hn1 h
          have hfl := hlayers_f l
          rw [hm, hk] at hfl
          exact Finset.not_nonempty_empty
            (hfl ▸ (L.eraseEmptyLayer hk).mem_nonemptyLayerIndices_iff.mp hl)
        have hspec := Classical.choose_spec (Fin.exists_succAbove_eq hne)
        have hinj : f (Classical.choose (Fin.exists_succAbove_eq hne)) = f l := by
          ext
          change (k'.succAbove (Classical.choose (Fin.exists_succAbove_eq hne))).val = (f l).val
          rw [hspec]; simp
        exact f.injective hinj
      right_inv := fun ⟨m, hm⟩ ↦ by
        dsimp only
        ext1
        have hne : Fin.cast hn1 m ≠ k' := fun h ↦ by
          have hm' : m = k := Fin.cast_injective hn1 h
          have hm_ne := L.mem_nonemptyLayerIndices_iff.mp hm
          rw [hm', hk] at hm_ne
          exact Finset.not_nonempty_empty hm_ne
        have hspec := Classical.choose_spec (Fin.exists_succAbove_eq hne)
        ext; change (k'.succAbove (Classical.choose (Fin.exists_succAbove_eq hne))).val = m.val
        rw [hspec]; simp
      map_rel_iff' := fun {a b} ↦ f.le_iff_le }
  have hcard : (L.eraseEmptyLayer hk).nonemptyLayerIndices.card = L.nonemptyLayerIndices.card := by
    rw [← Fintype.card_coe (L.eraseEmptyLayer hk).nonemptyLayerIndices,
      ← Fintype.card_coe L.nonemptyLayerIndices]
    exact Fintype.card_congr e.toEquiv
  let iso1 := (L.eraseEmptyLayer hk).nonemptyLayerIndices.orderIsoOfFin rfl
  let iso2 := L.nonemptyLayerIndices.orderIsoOfFin rfl
  let phi : Fin (L.eraseEmptyLayer hk).nonemptyLayerIndices.card ≃o
      Fin L.nonemptyLayerIndices.card := Fin.castOrderIso hcard
  have hiso_eq : (iso1.trans e).trans iso2.symm = phi := Subsingleton.elim _ _
  have hiso_point : ∀ r : Fin (L.eraseEmptyLayer hk).nonemptyLayerIndices.card,
      f (iso1 r).1 = (iso2 (phi r)).1 := by
    intro r
    have h1 : iso2.symm (e (iso1 r)) = phi r := congrArg (fun g ↦ g r) hiso_eq
    have h2 : e (iso1 r) = iso2 (phi r) := by
      rw [← h1, OrderIso.apply_symm_apply]
    exact congrArg Subtype.val h2
  have hnum_eq : (L.eraseEmptyLayer hk).toOrderedRelayPartition.numStages =
      L.toOrderedRelayPartition.numStages := hcard
  refine OrderedRelayPartition.ext hnum_eq (heq_fin_fun hnum_eq _ _ fun r ↦ ?_)
  change (L.eraseEmptyLayer hk).layers (iso1 r).1 = L.layers (iso2 (Fin.cast hnum_eq r)).1
  rw [hlayers_f, hiso_point r]
  rfl

private lemma sum_layerCondEntropy_eraseEmptyLayer_le {d : ℕ} {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L : Layering d) {k : Fin L.numLayers} (hk : L.layers k = ∅) (S : Finset (Fin d)) :
    ∑ l ∈ Finset.Icc (0 : ℤ) ((L.eraseEmptyLayer hk).numLayers : ℤ),
        layerCondEntropy (L.eraseEmptyLayer hk).three_le P
          ((L.eraseEmptyLayer hk).activeSet S) ((L.eraseEmptyLayer hk).condSet S) l ≤
      ∑ l ∈ Finset.Icc (0 : ℤ) (L.numLayers : ℤ),
        layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) l := by
  classical
  have hk_lt : k.val < L.numLayers - 1 := L.eraseEmptyLayer_ne_last hk
  let L' := L.eraseEmptyLayer hk
  have hL'_num : (L'.numLayers : ℤ) = (L.numLayers : ℤ) - 1 := by
    rw [Layering.eraseEmptyLayer_numLayers]; have := L.numLayers_pos; omega
  let S1 := Finset.Ico (0 : ℤ) (k.val : ℤ)
  let S2 := Finset.Icc ((k.val : ℤ) + 1) ((L.numLayers : ℤ) - 1)
  have hIcc_L' : Finset.Icc (0 : ℤ) (L'.numLayers : ℤ) =
      insert (k.val : ℤ) (S1 ∪ S2) := by
    ext l; simp only [S1, S2, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_union, hL'_num]
    omega
  have hnot_k : (k.val : ℤ) ∉ S1 ∪ S2 := by
    simp only [S1, S2, Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
  have hdisj_12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro l hl1 hl2
    simp only [S1, Finset.mem_Ico] at hl1
    simp only [S2, Finset.mem_Icc] at hl2
    omega
  have hsum_L' : (∑ l ∈ Finset.Icc (0 : ℤ) (L'.numLayers : ℤ),
        layerCondEntropy L'.three_le P (L'.activeSet S) (L'.condSet S) l) =
      layerCondEntropy L'.three_le P (L'.activeSet S) (L'.condSet S) (k.val : ℤ) +
        ((∑ l ∈ S1, layerCondEntropy L'.three_le P (L'.activeSet S) (L'.condSet S) l) +
         (∑ l ∈ S2, layerCondEntropy L'.three_le P (L'.activeSet S) (L'.condSet S) l)) := by
    rw [hIcc_L', Finset.sum_insert hnot_k, Finset.sum_union hdisj_12]
  let T2 := Finset.Icc ((k.val : ℤ) + 2) (L.numLayers : ℤ)
  have hIcc_L : Finset.Icc (0 : ℤ) (L.numLayers : ℤ) =
      insert (k.val : ℤ) (insert ((k.val : ℤ) + 1) (S1 ∪ T2)) := by
    ext l; simp only [S1, T2, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_union]
    omega
  have hnot_k_L : (k.val : ℤ) ∉ insert ((k.val : ℤ) + 1) (S1 ∪ T2) := by
    simp only [S1, T2, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
  have hnot_kp1_L : (k.val : ℤ) + 1 ∉ S1 ∪ T2 := by
    simp only [S1, T2, Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
  have hdisj_1T2 : Disjoint S1 T2 := by
    rw [Finset.disjoint_left]; intro l hl1 hl2
    simp only [S1, Finset.mem_Ico] at hl1
    simp only [T2, Finset.mem_Icc] at hl2
    omega
  have hsum_L : (∑ l ∈ Finset.Icc (0 : ℤ) (L.numLayers : ℤ),
        layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) l) =
      (layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) (k.val : ℤ) +
        layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) ((k.val : ℤ) + 1)) +
      ((∑ l ∈ S1, layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) l) +
       (∑ l ∈ T2, layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) l)) := by
    rw [hIcc_L, Finset.sum_insert hnot_k_L, Finset.sum_insert hnot_kp1_L,
      Finset.sum_union hdisj_1T2]
    ring
  have hS1 : ∑ l ∈ S1, layerCondEntropy L'.three_le P (L'.activeSet S) (L'.condSet S) l =
      ∑ l ∈ S1, layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) l := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_lt : l < (k.val : ℤ) := (Finset.mem_Ico.mp hl).2
    have hlm1_lt : l - 1 < (k.val : ℤ) := by omega
    exact layerCondEntropy_congr L'.three_le P
      (by dsimp only [L']; rw [L.eraseEmptyLayer_activeSet hk S l,
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hl_lt))])
      (by dsimp only [L']; rw [L.eraseEmptyLayer_activeSet hk S (l - 1),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlm1_lt))])
      (by dsimp only [L']; rw [L.eraseEmptyLayer_condSet hk S l,
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hl_lt))])
      (by dsimp only [L']; rw [L.eraseEmptyLayer_condSet hk S (l - 1),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlm1_lt))])
  have hS2 : ∑ l ∈ S2, layerCondEntropy L'.three_le P (L'.activeSet S) (L'.condSet S) l =
      ∑ l ∈ T2, layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) l := by
    refine Finset.sum_bij (fun l _ ↦ l + 1)
      (fun l hl ↦ by simp only [S2, T2, Finset.mem_Icc] at hl ⊢; omega)
      (fun a _ b _ h ↦ by omega)
      (fun m hm ↦ ⟨m - 1, by simp only [S2, T2, Finset.mem_Icc] at hm ⊢; omega, by omega⟩)
      (fun l hl ↦ ?_)
    have hl_ge : ¬(l < (k.val : ℤ)) := by
      have := (Finset.mem_Icc.mp hl).1; omega
    have hlm1_ge : ¬(l - 1 < (k.val : ℤ)) := by
      have := (Finset.mem_Icc.mp hl).1; omega
    exact layerCondEntropy_congr_idx L'.three_le P
      ((L.eraseEmptyLayer_activeSet hk S l).trans
        (ite_eq_right_iff.mpr fun h ↦ False.elim (hl_ge h)))
      ((L.eraseEmptyLayer_activeSet hk S (l - 1)).trans
        ((ite_eq_right_iff.mpr fun h ↦ False.elim (hlm1_ge h)).trans
          (congrArg (L.activeSet S) (by omega))))
      ((L.eraseEmptyLayer_condSet hk S l).trans
        (ite_eq_right_iff.mpr fun h ↦ False.elim (hl_ge h)))
      ((L.eraseEmptyLayer_condSet hk S (l - 1)).trans
        ((ite_eq_right_iff.mpr fun h ↦ False.elim (hlm1_ge h)).trans
          (congrArg (L.condSet S) (by omega))))
  have hmid : layerCondEntropy L'.three_le P (L'.activeSet S) (L'.condSet S) (k.val : ℤ) ≤
      layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) (k.val : ℤ) +
        layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) ((k.val : ℤ) + 1) := by
    have hAk_eq : L'.activeSet S (k.val : ℤ) = L.activeSet S ((k.val : ℤ) + 1) := by
      dsimp only [L']
      rw [L.eraseEmptyLayer_activeSet hk S k.val,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_irrefl _ h))]
    have hAkm1_eq : L'.activeSet S ((k.val : ℤ) - 1) = L.activeSet S ((k.val : ℤ) - 1) := by
      dsimp only [L']
      rw [L.eraseEmptyLayer_activeSet hk S ((k.val : ℤ) - 1),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega)))]
    have hCtk_eq : L'.condSet S (k.val : ℤ) = L.condSet S ((k.val : ℤ) + 1) := by
      dsimp only [L']
      rw [L.eraseEmptyLayer_condSet hk S k.val,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_irrefl _ h))]
    have hCtkm1_eq : L'.condSet S ((k.val : ℤ) - 1) = L.condSet S ((k.val : ℤ) - 1) := by
      dsimp only [L']
      rw [L.eraseEmptyLayer_condSet hk S ((k.val : ℤ) - 1),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega)))]
    rw [layerCondEntropy_def]
    have hleft := condEntropyRVBits_equiv_left P
      ((piFinsetCongr (α := X) hAk_eq).prodCongr (yhatSubCongr (Yhat := Yhat) hAkm1_eq))
      (fun ω ↦ (xSubRV (L'.activeSet S k.val) ω, yhatSubRV (L'.activeSet S (k.val - 1)) ω))
      (fun ω ↦ (xSubRV (L.activeSet S (k.val + 1)) ω, yhatSubRV (L.activeSet S (k.val - 1)) ω))
      (fun ω ↦ Prod.ext (by ext i; simp) (by ext i; simp))
      (fun ω ↦ (xSubRV (L'.condSet S k.val) ω, yhatSubRV (L'.condSet S (k.val - 1)) ω,
        yDestRV L'.three_le ω))
    have hright := condEntropyRVBits_equiv_right P
      ((piFinsetCongr (α := X) hCtk_eq).prodCongr
        ((yhatSubCongr (Yhat := Yhat) hCtkm1_eq).prodCongr (Equiv.refl _)))
      (fun ω ↦ (xSubRV (L.activeSet S (k.val + 1)) ω, yhatSubRV (L.activeSet S (k.val - 1)) ω))
      (fun ω ↦ (xSubRV (L'.condSet S k.val) ω, yhatSubRV (L'.condSet S (k.val - 1)) ω,
        yDestRV L'.three_le ω))
      (fun ω ↦ (xSubRV (L.condSet S (k.val + 1)) ω, yhatSubRV (L.condSet S (k.val - 1)) ω,
        yDestRV L.three_le ω))
      (fun ω ↦ Prod.ext (by ext i; simp) (Prod.ext (by ext i; simp) rfl))
    rw [hleft, hright, condEntropyRVBits_prod_left P]
    have hterm1 : condEntropyRVBits P (yhatSubRV (L.activeSet S ((k.val : ℤ) - 1)))
          (fun ω ↦ (xSubRV (L.condSet S ((k.val : ℤ) + 1)) ω,
            yhatSubRV (L.condSet S ((k.val : ℤ) - 1)) ω, yDestRV L.three_le ω)) ≤
        layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) (k.val : ℤ) := by
      rw [layerCondEntropy_def]
      have hAk_empty : L.activeSet S (k.val : ℤ) = ∅ := L.activeSet_at_empty hk S
      have hSub : Subsingleton (∀ i : ↥(L.activeSet S (k.val : ℤ)), X i.1) :=
        ⟨fun f g ↦ funext fun i ↦
          False.elim (by rw [hAk_empty] at i; exact Finset.notMem_empty _ i.2)⟩
      let instUniq : Unique (∀ i : ↥(L.activeSet S (k.val : ℤ)), X i.1) :=
        ⟨⟨fun i ↦ False.elim (by rw [hAk_empty] at i; exact Finset.notMem_empty _ i.2)⟩,
          fun _ ↦ hSub.elim _ _⟩
      let eEmp := @Equiv.uniqueProd
        (∀ i : {i : relayNodes d // i.1 ∈ L.activeSet S ((k.val : ℤ) - 1)}, Yhat i.1.1)
        (∀ i : ↥(L.activeSet S (k.val : ℤ)), X i.1) instUniq
      have hcond_sub : L.condSet S (k.val : ℤ) ⊆ L.condSet S ((k.val : ℤ) + 1) := by
        rw [L.condSet_at_empty hk S, L.condSet_def]
        intro i hi
        refine Finset.mem_sdiff.mpr ⟨L.prefixLayers_mono (by omega) hi, fun hiA ↦ ?_⟩
        obtain ⟨_, hrel, heq⟩ := L.mem_activeSet_iff.mp hiA
        obtain ⟨_, hle⟩ := L.mem_prefixLayers_iff.mp hi
        omega
      let g : ((∀ i : ↥(L.condSet S ((k.val : ℤ) + 1)), X i.1) ×
            (∀ i : {i : relayNodes d // i.1 ∈ L.condSet S ((k.val : ℤ) - 1)}, Yhat i.1.1) ×
            Y (destNode d L.three_le)) →
          ((∀ i : ↥(L.condSet S (k.val : ℤ)), X i.1) ×
            (∀ i : {i : relayNodes d // i.1 ∈ L.condSet S ((k.val : ℤ) - 1)}, Yhat i.1.1) ×
            Y (destNode d L.three_le)) :=
        fun t ↦ (fun i ↦ t.1 ⟨i.1, hcond_sub i.2⟩, t.2.1, t.2.2)
      have hcomp : (fun ω : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
            (∀ i : relayNodes d, Yhat i.1) ↦
          (xSubRV (L.condSet S (k.val : ℤ)) ω,
            yhatSubRV (L.condSet S ((k.val : ℤ) - 1)) ω, yDestRV L.three_le ω)) =
          g ∘ fun ω ↦ (xSubRV (L.condSet S ((k.val : ℤ) + 1)) ω,
            yhatSubRV (L.condSet S ((k.val : ℤ) - 1)) ω, yDestRV L.three_le ω) := by
        funext ω
        refine Prod.ext (funext fun i ↦ ?_) rfl
        exact (xSubRV_apply (L.condSet S (k.val : ℤ)) ω i).trans
          (xSubRV_apply (L.condSet S ((k.val : ℤ) + 1)) ω ⟨i.1, hcond_sub i.2⟩).symm
      calc condEntropyRVBits P (yhatSubRV (L.activeSet S ((k.val : ℤ) - 1)))
            (fun ω ↦ (xSubRV (L.condSet S ((k.val : ℤ) + 1)) ω,
              yhatSubRV (L.condSet S ((k.val : ℤ) - 1)) ω, yDestRV L.three_le ω))
        _ ≤ condEntropyRVBits P (yhatSubRV (L.activeSet S ((k.val : ℤ) - 1)))
              (fun ω ↦ (xSubRV (L.condSet S (k.val : ℤ)) ω,
                yhatSubRV (L.condSet S ((k.val : ℤ) - 1)) ω, yDestRV L.three_le ω)) := by
            rw [hcomp]
            exact condEntropyRVBits_le_comp_right P _ _ g
        _ = condEntropyRVBits P
              (fun ω ↦ (xSubRV (L.activeSet S (k.val : ℤ)) ω,
                yhatSubRV (L.activeSet S ((k.val : ℤ) - 1)) ω))
              (fun ω ↦ (xSubRV (L.condSet S (k.val : ℤ)) ω,
                yhatSubRV (L.condSet S ((k.val : ℤ) - 1)) ω, yDestRV L.three_le ω)) :=
            condEntropyRVBits_equiv_left P eEmp.symm
              (yhatSubRV (L.activeSet S ((k.val : ℤ) - 1)))
              (fun ω ↦ (xSubRV (L.activeSet S (k.val : ℤ)) ω,
                yhatSubRV (L.activeSet S ((k.val : ℤ) - 1)) ω))
              (fun ω ↦ Prod.ext (hSub.elim _ _) rfl) _
    have hterm2 : condEntropyRVBits P (xSubRV (L.activeSet S ((k.val : ℤ) + 1)))
          (fun ω ↦ (yhatSubRV (L.activeSet S ((k.val : ℤ) - 1)) ω,
            (xSubRV (L.condSet S ((k.val : ℤ) + 1)) ω,
              yhatSubRV (L.condSet S ((k.val : ℤ) - 1)) ω, yDestRV L.three_le ω))) =
        layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) ((k.val : ℤ) + 1) := by
      rw [layerCondEntropy_def]
      have hA_eq : L.activeSet S ((k.val : ℤ) + 1 - 1) = ∅ := by
        simpa [add_sub_cancel_right] using L.activeSet_at_empty hk S
      have hSub : Subsingleton
          (∀ i : {i : relayNodes d // i.1 ∈ L.activeSet S ((k.val : ℤ) + 1 - 1)}, Yhat i.1.1) :=
        ⟨fun f g ↦ funext fun i ↦ False.elim (by rw [hA_eq] at i; exact Finset.notMem_empty _ i.2)⟩
      let instUniq : Unique
          (∀ i : {i : relayNodes d // i.1 ∈ L.activeSet S ((k.val : ℤ) + 1 - 1)}, Yhat i.1.1) :=
        ⟨⟨fun i ↦ False.elim (by rw [hA_eq] at i; exact Finset.notMem_empty _ i.2)⟩,
          fun _ ↦ hSub.elim _ _⟩
      let eEmpL := @Equiv.prodUnique (∀ i : ↥(L.activeSet S ((k.val : ℤ) + 1)), X i.1)
        (∀ i : {i : relayNodes d // i.1 ∈ L.activeSet S ((k.val : ℤ) + 1 - 1)}, Yhat i.1.1)
        instUniq
      have hL_eq : condEntropyRVBits P (xSubRV (L.activeSet S ((k.val : ℤ) + 1)))
            (fun ω ↦ (xSubRV (L.condSet S ((k.val : ℤ) + 1)) ω,
              yhatSubRV (L.condSet S ((k.val : ℤ) + 1 - 1)) ω, yDestRV L.three_le ω)) =
          condEntropyRVBits P
            (fun ω ↦ (xSubRV (L.activeSet S ((k.val : ℤ) + 1)) ω,
              yhatSubRV (L.activeSet S ((k.val : ℤ) + 1 - 1)) ω))
            (fun ω ↦ (xSubRV (L.condSet S ((k.val : ℤ) + 1)) ω,
              yhatSubRV (L.condSet S ((k.val : ℤ) + 1 - 1)) ω, yDestRV L.three_le ω)) :=
        condEntropyRVBits_equiv_left P eEmpL.symm
          (xSubRV (L.activeSet S ((k.val : ℤ) + 1)))
          (fun ω ↦ (xSubRV (L.activeSet S ((k.val : ℤ) + 1)) ω,
            yhatSubRV (L.activeSet S ((k.val : ℤ) + 1 - 1)) ω))
          (fun ω ↦ Prod.ext rfl (hSub.elim _ _)) _
      rw [← hL_eq]
      have hC_split : L.condSet S ((k.val : ℤ) + 1 - 1) =
          L.activeSet S ((k.val : ℤ) - 1) ∪ L.condSet S ((k.val : ℤ) - 1) := by
        rw [add_sub_cancel_right, L.condSet_at_empty hk S, L.activeSet_union_condSet]
      have hC_disj : Disjoint (L.activeSet S ((k.val : ℤ) - 1)) (L.condSet S ((k.val : ℤ) - 1)) :=
        L.disjoint_activeSet_condSet S ((k.val : ℤ) - 1)
      let eYh := (yhatSubCongr (Yhat := Yhat) hC_split).trans
        (yhatSubUnionEquiv (Yhat := Yhat) hC_disj)
      let eR : ((∀ i : {i : relayNodes d // i.1 ∈ L.activeSet S ((k.val : ℤ) - 1)}, Yhat i.1.1) ×
            ((∀ i : ↥(L.condSet S ((k.val : ℤ) + 1)), X i.1) ×
              (∀ i : {i : relayNodes d // i.1 ∈ L.condSet S ((k.val : ℤ) - 1)}, Yhat i.1.1) ×
              Y (destNode d L.three_le))) ≃
          ((∀ i : ↥(L.condSet S ((k.val : ℤ) + 1)), X i.1) ×
            (∀ i : {i : relayNodes d // i.1 ∈ L.condSet S ((k.val : ℤ) + 1 - 1)}, Yhat i.1.1) ×
            Y (destNode d L.three_le)) :=
        { toFun := fun t ↦ (t.2.1, eYh.symm (t.1, t.2.2.1), t.2.2.2)
          invFun := fun p ↦ ((eYh p.2.1).1, (p.1, (eYh p.2.1).2, p.2.2))
          left_inv := fun ⟨yh1, ⟨x, yh2, yd⟩⟩ ↦ by simp
          right_inv := fun ⟨x, yh, yd⟩ ↦ by simp }
      exact condEntropyRVBits_equiv_right P eR
        (xSubRV (L.activeSet S ((k.val : ℤ) + 1)))
        (fun ω ↦ (yhatSubRV (L.activeSet S ((k.val : ℤ) - 1)) ω,
          (xSubRV (L.condSet S ((k.val : ℤ) + 1)) ω,
            yhatSubRV (L.condSet S ((k.val : ℤ) - 1)) ω, yDestRV L.three_le ω)))
        (fun ω ↦ (xSubRV (L.condSet S ((k.val : ℤ) + 1)) ω,
          yhatSubRV (L.condSet S ((k.val : ℤ) + 1 - 1)) ω, yDestRV L.three_le ω))
        (fun ω ↦ Prod.ext rfl (Prod.ext (by
          ext i
          change eYh.symm (yhatSubRV (L.activeSet S ((k.val : ℤ) - 1)) ω,
            yhatSubRV (L.condSet S ((k.val : ℤ) - 1)) ω) i =
            yhatSubRV (L.condSet S ((k.val : ℤ) + 1 - 1)) ω i
          dsimp only [eYh]
          rw [Equiv.symm_trans_apply, yhatSubCongr_symm_apply]
          by_cases hi : i.1.1 ∈ L.activeSet S ((k.val : ℤ) - 1)
          · rw [yhatSubUnionEquiv_symm_apply_left hC_disj _ ⟨i.1, hC_split ▸ i.2⟩ hi]
            exact (yhatSubRV_apply _ ω _).trans
              (yhatSubRV_apply (L.condSet S ((k.val : ℤ) + 1 - 1)) ω i).symm
          · have hi2 : i.1.1 ∈ L.condSet S ((k.val : ℤ) - 1) :=
              (Finset.mem_union.mp (hC_split ▸ i.2)).resolve_left hi
            rw [yhatSubUnionEquiv_symm_apply_right hC_disj _ ⟨i.1, hC_split ▸ i.2⟩ hi2]
            exact (yhatSubRV_apply _ ω _).trans
              (yhatSubRV_apply (L.condSet S ((k.val : ℤ) + 1 - 1)) ω i).symm) rfl))
    linarith [hterm1, hterm2]
  rw [hsum_L', hsum_L, hS1, hS2]
  linarith [hmid]

private lemma sum_layerCondEntropy_toOrderedRelayPartition_le {d : ℕ} {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L : Layering d) (S : Finset (Fin d)) :
    ∑ l ∈ Finset.Icc (0 : ℤ) (L.toOrderedRelayPartition.numStages : ℤ),
        stageCondEntropy L.toOrderedRelayPartition.three_le P
          (L.toOrderedRelayPartition.activeSet S) (L.toOrderedRelayPartition.condSet S) l ≤
      ∑ l ∈ Finset.Icc (0 : ℤ) (L.numLayers : ℤ),
        layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) l := by
  classical
  have hstrong : ∀ n : ℕ, ∀ L : Layering d, L.numLayers = n →
      ∑ l ∈ Finset.Icc (0 : ℤ) (L.toOrderedRelayPartition.numStages : ℤ),
          stageCondEntropy L.toOrderedRelayPartition.three_le P
            (L.toOrderedRelayPartition.activeSet S) (L.toOrderedRelayPartition.condSet S) l ≤
        ∑ l ∈ Finset.Icc (0 : ℤ) (L.numLayers : ℤ),
          layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) l := by
    intro n
    induction n with
    | zero =>
      intro L hL
      exfalso
      have := L.numLayers_pos
      omega
    | succ m ih =>
      intro L hL
      by_cases hex : ∃ k : Fin L.numLayers, L.layers k = ∅
      · obtain ⟨k, hk⟩ := hex
        let L' := L.eraseEmptyLayer hk
        have hL' : L'.numLayers = m := by rw [Layering.eraseEmptyLayer_numLayers, hL]; rfl
        have hpart : L'.toOrderedRelayPartition = L.toOrderedRelayPartition :=
          L.eraseEmptyLayer_toOrderedRelayPartition hk
        have hstep := sum_layerCondEntropy_eraseEmptyLayer_le P L hk S
        have ih' := ih L' hL'
        rw [hpart] at ih'
        exact ih'.trans hstep
      · push Not at hex
        have hmem_all : L.nonemptyLayerIndices = Finset.univ := by
          ext k
          simp only [Layering.mem_nonemptyLayerIndices_iff, Finset.mem_univ, iff_true]
          exact hex k
        have hcard : L.nonemptyLayerIndices.card = L.numLayers := by
          rw [hmem_all, Finset.card_univ, Fintype.card_fin]
        let eUniv : ↥L.nonemptyLayerIndices ≃o Fin L.numLayers :=
          { toFun := fun x ↦ x.1
            invFun := fun x ↦ ⟨x, hmem_all ▸ Finset.mem_univ x⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        let iso := L.nonemptyLayerIndices.orderIsoOfFin rfl
        have hiso_eq : iso.trans eUniv = Fin.castOrderIso hcard := Subsingleton.elim _ _
        have hiso_val : ∀ r : Fin L.toOrderedRelayPartition.numStages,
            (iso (Fin.cast rfl r)).1.val = r.val := fun r ↦ by
          have hr := congrArg (fun g ↦ (g (Fin.cast rfl r)).val) hiso_eq
          exact hr
        have hnum : L.toOrderedRelayPartition.numStages = L.numLayers := hcard
        have hpart : ∀ l : ℤ, L.toOrderedRelayPartition.partSet l = L.layerSet l := fun l ↦ by
          rw [OrderedRelayPartition.partSet_def, L.layerSet_def]
          split_ifs with h1 h2 h2
          · rw [L.toOrderedRelayPartition_parts]
            congr 1; ext; exact hiso_val _
          · exfalso; omega
          · exfalso; omega
          · rfl
        have hact : ∀ l : ℤ,
            L.toOrderedRelayPartition.activeSet S l = L.activeSet S l := fun l ↦ by
          rw [OrderedRelayPartition.activeSet_def, L.activeSet_def, hpart l]
        have hpref : ∀ l : ℤ,
            L.toOrderedRelayPartition.prefixParts l = L.prefixLayers l := fun l ↦ by
          rw [OrderedRelayPartition.prefixParts_def, L.prefixLayers_def]
          exact Finset.biUnion_congr rfl fun q _ ↦ hpart q
        have hcond : ∀ l : ℤ,
            L.toOrderedRelayPartition.condSet S l = L.condSet S l := fun l ↦ by
          rw [OrderedRelayPartition.condSet_def, L.condSet_def, hpref l, hact l]
        rw [hnum]
        refine Finset.sum_le_sum fun l _ ↦ le_of_eq ?_
        rw [← layerCondEntropy_eq_stageCondEntropy]
        exact layerCondEntropy_congr L.three_le P (hact l) (hact (l - 1))
          (hcond l) (hcond (l - 1))
  exact hstrong L.numLayers L rfl

/-- Compactifying a `Layering` into an `OrderedRelayPartition` by deleting empty intermediate
layers never decreases the compression-rate upper bound `layerRateBound`:
`layerRateBound P L S ≤ orderedPartitionRateBound P L.toOrderedRelayPartition S`. -/
theorem layerRateBound_le_orderedPartitionRateBound {d : ℕ} {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L : Layering d) (S : Finset (Fin d)) :
    layerRateBound P L S ≤ orderedPartitionRateBound P L.toOrderedRelayPartition S := by
  rw [layerRateBound_def, orderedPartitionRateBound_def]
  linarith [sum_layerCondEntropy_toOrderedRelayPartition_le P L S]

/-- Any compression-rate vector inside the layering rate region `layerRateRegion P L` also lies
in the compactified ordered-partition rate region
`orderedPartitionRateRegion P L.toOrderedRelayPartition`. -/
theorem layerRateRegion_subset_orderedPartitionRateRegion {d : ℕ} {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L : Layering d) :
    layerRateRegion P L ⊆ orderedPartitionRateRegion P L.toOrderedRelayPartition := by
  intro Rhat hRhat
  rw [mem_orderedPartitionRateRegion_iff]
  intro S hS_sub hS_ne
  exact (mem_layerRateRegion_iff.mp hRhat S hS_sub hS_ne).trans_le
    (layerRateBound_le_orderedPartitionRateBound P L S)

end Compactification

end Papers.arxiv_2209_10017
