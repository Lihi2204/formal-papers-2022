module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Weilacher, "Computable vs Descriptive
   Combinatorics of Local Problems on Trees", arXiv:2208.06689,
   https://arxiv.org/abs/2208.06689, DOI: https://doi.org/10.1017/jsl.2023.47. Original paper
   copyright (c) 2024 Felix Weilacher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06689.Defs
import Papers.arxiv_2208_06689.ToastColoring
import PaperLib.SetTheory.Descriptive.BaireToast
import PaperLib.SetTheory.Descriptive.BorelGraph
import PaperLib.SetTheory.Descriptive.LusinNovikov

/-!
# Baire-Measurable Toast Coloring for Full LCLs (`BAIRE`)

This module proves `inBAIRE_of_isFull` (`IsFull hΔ P → InBAIRE P`, following the toast-coloring
construction of Proposition 6.4 in `[G+_trees]`): given an acyclic Borel truly `Δ`-regular simple
graph `G` on a Polish space `X` and a full LCL `P` (with witness parameter `l ≥ 1` and `l`-full
set `V' ⊆ P.V`), we extract a Borel `(2 * l)`-toast on the complement of a `G`-invariant meager
Borel set `M` and apply the canonical deterministic solver `solvePiece` from `ToastColoring` to
the finite Borel-ordered piece descriptors.
-/

public section

namespace Papers.arxiv_2208_06689

open Set SimpleGraph Descriptive

/-! ### Finite Sublist Enumeration and Borel Sub-Finset Extraction -/

private def allSublistsRange : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => allSublistsRange n ++ (allSublistsRange n).map (· ++ [n])

private lemma mem_allSublistsRange {n : ℕ} {L : List ℕ} :
    L ∈ allSublistsRange n ↔ L.Pairwise (· < ·) ∧ ∀ x ∈ L, x < n := by
  induction n generalizing L with
  | zero =>
    simp only [allSublistsRange, List.mem_singleton, Nat.not_lt_zero, imp_false]
    refine ⟨fun h ↦ h ▸ ⟨List.Pairwise.nil, by simp⟩, fun ⟨_, hlt⟩ ↦ ?_⟩
    cases L with
    | nil => rfl
    | cons a _ => exact False.elim (hlt a (List.mem_cons_self ..))
  | succ n ih =>
    simp only [allSublistsRange, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨hp, hlt⟩ | ⟨M, ⟨hp, hlt⟩, rfl⟩)
      · exact ⟨hp, fun x hx ↦ Nat.lt_succ_of_lt (hlt x hx)⟩
      · refine ⟨List.pairwise_append.mpr ⟨hp, by simp, fun a ha b hb ↦ by
          rw [List.mem_singleton.mp hb]; exact hlt a ha⟩, fun x hx ↦ ?_⟩
        rcases List.mem_append.mp hx with hxM | hx1
        · exact Nat.lt_succ_of_lt (hlt x hxM)
        · rw [List.mem_singleton.mp hx1]; exact Nat.lt_succ_self n
    · rintro ⟨hp, hlt⟩
      by_cases hn : n ∈ L
      · right
        have hne : L ≠ [] := fun h ↦ by simp [h] at hn
        let M := L.dropLast; let a := L.getLast hne
        have hL_eq : L = M ++ [a] := (List.dropLast_append_getLast hne).symm
        have hp' : M.Pairwise (· < ·) ∧ ∀ x ∈ M, x < a := by
          rw [hL_eq, List.pairwise_append] at hp
          exact ⟨hp.1, fun x hx ↦ hp.2.2 x hx a (List.mem_singleton_self a)⟩
        have ha_eq : a = n := by
          have ha_lt : a < n + 1 := hlt a (List.getLast_mem hne)
          rcases List.mem_append.mp (hL_eq ▸ hn) with hnM | hn1
          · exact False.elim (Nat.lt_irrefl n
              (lt_of_lt_of_le (hp'.2 n hnM) (Nat.le_of_lt_succ ha_lt)))
          · exact (List.mem_singleton.mp hn1).symm
        exact ⟨M, ⟨hp'.1, fun x hx ↦ ha_eq ▸ hp'.2 x hx⟩, ha_eq ▸ hL_eq.symm⟩
      · left; exact ⟨hp, fun x hx ↦ Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hlt x hx))
          fun h ↦ hn (h ▸ hx)⟩

private lemma finsetBorelElem_strictMono {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] (B : BorelFinset Y) {i j : ℕ} (hij : i < j) (hj : j < B.card) :
    BorelLT (finsetBorelElem i B) (finsetBorelElem j B) := by
  let _ : LinearOrder Y := borelLinearOrder Y
  have hi : i < B.card := hij.trans hj
  rw [finsetBorelElem_eq_orderEmbOfFin hi, finsetBorelElem_eq_orderEmbOfFin hj]
  exact (@Finset.orderEmbOfFin Y (borelLinearOrder Y) B.toFinset _ rfl).strictMono
    (show (⟨i, hi⟩ : Fin B.toFinset.card) < ⟨j, hj⟩ from hij)

private lemma finsetBorelElem_inj {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] (B : BorelFinset Y) {i j : ℕ} (hi : i < B.card) (hj : j < B.card)
    (heq : finsetBorelElem i B = finsetBorelElem j B) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := finsetBorelElem_strictMono B hlt hj
    rw [heq] at this; exact borelLT_irrefl _ this
  · have := finsetBorelElem_strictMono B hgt hi
    rw [heq] at this; exact borelLT_irrefl _ this

private noncomputable def borelListSubset {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] (L : List ℕ) (B : BorelFinset Y) : BorelFinset Y := by
  classical
  exact BorelFinset.ofFinset ((Finset.univ : Finset (Fin L.length)).image
    fun j ↦ finsetBorelElem (getNat L j.1) B)

private lemma mem_borelListSubset {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] {L : List ℕ} {B : BorelFinset Y} {y : Y} :
    y ∈ borelListSubset L B ↔ ∃ j : Fin L.length, finsetBorelElem (getNat L j.1) B = y := by
  classical
  simp [borelListSubset, BorelFinset.mem_ofFinset]

private lemma card_and_elem_borelListSubset {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] {L : List ℕ} {B : BorelFinset Y}
    (hL : L.Pairwise (· < ·)) (hLlt : ∀ x ∈ L, x < B.card) :
    (borelListSubset L B).card = L.length ∧
      ∀ j < L.length,
        finsetBorelElem j (borelListSubset L B) = finsetBorelElem (getNat L j) B := by
  classical
  let _ : LinearOrder Y := borelLinearOrder Y
  have hf_strict : StrictMono (fun j : Fin L.length ↦ finsetBorelElem (getNat L j.1) B) := by
    intro j₁ j₂ h12
    have hlt_nat : getNat L j₁.1 < getNat L j₂.1 := by
      rw [getNat_eq_getElem j₁.2, getNat_eq_getElem j₂.2]
      exact List.pairwise_iff_getElem.mp hL j₁.1 j₂.1 j₁.2 j₂.2 h12
    exact finsetBorelElem_strictMono B hlt_nat
      (hLlt _ (by rw [getNat_eq_getElem j₂.2]; exact List.getElem_mem j₂.2))
  have hcard : (borelListSubset L B).card = L.length := by
    rw [borelListSubset, BorelFinset.card_ofFinset,
      Finset.card_image_of_injective _ hf_strict.injective, Finset.card_univ, Fintype.card_fin]
  have hcard_to : (borelListSubset L B).toFinset.card = L.length := by
    simpa [BorelFinset.card_def] using hcard
  refine ⟨hcard, fun j hj ↦ ?_⟩
  let g : Fin (borelListSubset L B).toFinset.card → Y :=
    fun i ↦ finsetBorelElem (getNat L i.1) B
  have hg_strict : StrictMono g := fun a b hab ↦
    hf_strict (show (⟨a.1, hcard_to ▸ a.2⟩ : Fin L.length) < ⟨b.1, hcard_to ▸ b.2⟩ from hab)
  have hg_mem : ∀ i, g i ∈ (borelListSubset L B).toFinset := fun i ↦
    BorelFinset.mem_def.mp (mem_borelListSubset.mpr ⟨⟨i.1, hcard_to ▸ i.2⟩, rfl⟩)
  have heq_emb : g =
      @Finset.orderEmbOfFin Y (borelLinearOrder Y) (borelListSubset L B).toFinset _ rfl :=
    Finset.orderEmbOfFin_unique (s := (borelListSubset L B).toFinset) rfl hg_mem hg_strict
  rw [finsetBorelElem_eq_orderEmbOfFin (hcard.symm ▸ hj)]
  exact (congrFun heq_emb ⟨j, hcard_to.symm ▸ hj⟩).symm

private lemma measurable_borelListSubset_on_card {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (k : ℕ) {L : List ℕ}
    (hL : L.Pairwise (· < ·)) (hLlt : ∀ x ∈ L, x < k) :
    Measurable fun B : BorelFinset Y ↦ if B.card = k then borelListSubset L B else ∅ := by
  let g : BorelFinset Y → BorelFinset Y := fun B ↦ if B.card = k then borelListSubset L B else ∅
  refine measurable_borelFinset_of_measurableSet_mem ?_ ?_
  · have hset : {p : BorelFinset Y × Y | p.2 ∈ g p.1} =
        {p : BorelFinset Y × Y | p.1.card = k} ∩
          ⋃ j : Fin L.length,
            {p : BorelFinset Y × Y | finsetBorelElem (getNat L j.1) p.1 = p.2} := by
      ext ⟨B, y⟩
      simp only [g, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
      by_cases hk : B.card = k
      · simp [hk, mem_borelListSubset]
      · simp [hk, BorelFinset.notMem_empty]
    rw [hset]
    refine ((measurable_borelFinsetCard.comp measurable_fst) (measurableSet_singleton k)).inter ?_
    refine MeasurableSet.iUnion fun j ↦ ?_
    exact ((measurable_finsetBorelElem (getNat L j.1)).comp
      measurable_fst).measurableSet_eq_of_standardBorel measurable_snd
  · have hcard : (fun B : BorelFinset Y ↦ (g B).card) = fun B ↦
        if B.card = k then L.length else 0 := funext fun B ↦ by
      dsimp only [g]; split_ifs with hk
      · exact (card_and_elem_borelListSubset hL (fun x hx ↦ hk.symm ▸ hLlt x hx)).1
      · exact BorelFinset.card_empty
    rw [hcard]
    exact Measurable.ite (measurable_borelFinsetCard (measurableSet_singleton k))
      measurable_const measurable_const

/-! ### Measurable List-Operation Lemmas -/

private lemma measurableSet_find?_eq {α β : Type*} [MeasurableSpace α]
    (L : List β) (P : β → α → Bool) (hP : ∀ b ∈ L, MeasurableSet {a | P b a = true})
    (opt : Option β) : MeasurableSet {a | L.find? (fun b ↦ P b a) = opt} := by
  induction L with
  | nil =>
    by_cases h : (none : Option β) = opt
    · rw [show {a : α | ([] : List β).find? (fun b ↦ P b a) = opt} = Set.univ by ext; simp [h]]
      exact MeasurableSet.univ
    · rw [show {a : α | ([] : List β).find? (fun b ↦ P b a) = opt} = ∅ by ext; simp [h]]
      exact MeasurableSet.empty
  | cons b rest ih =>
    have hset : {a | (b :: rest).find? (fun x ↦ P x a) = opt} =
        ({a | P b a = true} ∩ {a | some b = opt}) ∪
          ({a | P b a = true}ᶜ ∩ {a | rest.find? (fun x ↦ P x a) = opt}) := by
      ext a; simp only [List.find?_cons, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
      cases hPb : P b a <;> simp
    rw [hset]
    have hconst : MeasurableSet {a : α | some b = opt} := by
      by_cases h : some b = opt <;> simp [h]
    exact ((hP b (List.mem_cons_self ..)).inter hconst).union
      ((hP b (List.mem_cons_self ..)).compl.inter (ih fun x hx ↦ hP x (List.mem_cons_of_mem _ hx)))

private lemma measurableSet_filter_eq {α β : Type*} [MeasurableSpace α]
    (L : List β) (P : β → α → Bool) (hP : ∀ b ∈ L, MeasurableSet {a | P b a = true})
    (S : List β) : MeasurableSet {a | L.filter (fun b ↦ P b a) = S} := by
  induction L generalizing S with
  | nil =>
    by_cases h : ([] : List β) = S
    · rw [show {a : α | ([] : List β).filter (fun b ↦ P b a) = S} = Set.univ by
        ext; simp [← h]]
      exact MeasurableSet.univ
    · rw [show {a : α | ([] : List β).filter (fun b ↦ P b a) = S} = ∅ by ext; simp [h]]
      exact MeasurableSet.empty
  | cons b rest ih =>
    have hb_meas := hP b (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, MeasurableSet {a | P x a = true} :=
      fun x hx ↦ hP x (List.mem_cons_of_mem _ hx)
    cases S with
    | nil =>
      have hset : {a | (b :: rest).filter (fun x ↦ P x a) = []} =
          {a | P b a = true}ᶜ ∩ {a | rest.filter (fun x ↦ P x a) = []} := by
        ext a; simp only [List.filter_cons, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
        cases hPb : P b a <;> simp
      rw [hset]; exact hb_meas.compl.inter (ih hrest [])
    | cons s S' =>
      have hset : {a | (b :: rest).filter (fun x ↦ P x a) = s :: S'} =
          ({a | P b a = true} ∩ {a | b = s} ∩ {a | rest.filter (fun x ↦ P x a) = S'}) ∪
            ({a | P b a = true}ᶜ ∩ {a | rest.filter (fun x ↦ P x a) = s :: S'}) := by
        ext a; simp only [List.filter_cons, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
        cases hPb : P b a <;> simp
      rw [hset]
      have hconst : MeasurableSet {a : α | b = s} := by by_cases h : b = s <;> simp [h]
      exact ((hb_meas.inter hconst).inter (ih hrest S')).union
        (hb_meas.compl.inter (ih hrest (s :: S')))

/-! ### Borel Piece Descriptors and Their Measurability -/

private noncomputable def borelPortEntry {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] (GM : SimpleGraph Y) (Δ k u p : ℕ) (B : BorelFinset Y) : Option (ℕ × ℕ) := by
  classical
  exact if hp : p < Δ then
    let x := finsetBorelElem u B
    let y := GM.borelNeighborFn Δ ⟨p, hp⟩ x
    Option.casesOn ((List.range k).find? fun v ↦ decide (finsetBorelElem v B = y)) none fun v ↦
      Option.casesOn ((List.range Δ).find? fun q ↦
        if hq : q < Δ then decide (GM.borelNeighborFn Δ ⟨q, hq⟩ y = x) else false)
        none fun q ↦ some (v, q)
  else none

private noncomputable def borelPorts {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] (GM : SimpleGraph Y) (Δ : ℕ) (B : BorelFinset Y) :
    List (List (Option (ℕ × ℕ))) :=
  (List.range B.card).map fun u ↦ (List.range Δ).map fun p ↦ borelPortEntry GM Δ B.card u p B

private noncomputable def borelSubs {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] (𝒞 : Set (Finset Y)) (B : BorelFinset Y) : List (List ℕ) := by
  classical
  exact (allSublistsRange B.card).filter fun D ↦
    decide (0 < D.length ∧ D.length < B.card ∧ (borelListSubset D B).toFinset ∈ 𝒞)

private noncomputable def descOfBorelFinset {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] (GM : SimpleGraph Y) (Δ : ℕ) (𝒞 : Set (Finset Y)) (B : BorelFinset Y) :
    PieceDesc :=
  (B.card, borelPorts GM Δ B, borelSubs 𝒞 B)

private lemma measurableSet_borelPortEntry_eq {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {GM : SimpleGraph Y} (hGM : GM.IsBorelGraph)
    {Δ : ℕ} (hbd : ∀ x : Y, (GM.neighborSet x).encard ≤ Δ) (k u p : ℕ) (opt : Option (ℕ × ℕ)) :
    MeasurableSet {B : BorelFinset Y | borelPortEntry GM Δ k u p B = opt} := by
  classical
  by_cases hp : p < Δ
  · have hm_x : Measurable (finsetBorelElem (α := Y) u) := measurable_finsetBorelElem u
    have hm_y : Measurable
        (fun B : BorelFinset Y ↦ GM.borelNeighborFn Δ ⟨p, hp⟩ (finsetBorelElem u B)) :=
      (hGM.measurable_borelNeighborFn hbd ⟨p, hp⟩).comp hm_x
    let P₁ : ℕ → BorelFinset Y → Bool := fun v B ↦
      decide (finsetBorelElem v B = GM.borelNeighborFn Δ ⟨p, hp⟩ (finsetBorelElem u B))
    let P₂ : ℕ → BorelFinset Y → Bool := fun q B ↦
      if hq : q < Δ then
        decide (GM.borelNeighborFn Δ ⟨q, hq⟩ (GM.borelNeighborFn Δ ⟨p, hp⟩ (finsetBorelElem u B)) =
          finsetBorelElem u B)
      else false
    have hP₁ : ∀ v ∈ List.range k, MeasurableSet {B : BorelFinset Y | P₁ v B = true} := fun v _ ↦ by
      simpa only [P₁, decide_eq_true_eq] using
        (measurable_finsetBorelElem v).measurableSet_eq_of_standardBorel hm_y
    have hP₂ : ∀ q ∈ List.range Δ, MeasurableSet {B : BorelFinset Y | P₂ q B = true} :=
      fun q hq ↦ by
      have hq' : q < Δ := List.mem_range.mp hq
      have hmeas := ((hGM.measurable_borelNeighborFn hbd ⟨q, hq'⟩).comp
        hm_y).measurableSet_eq_of_standardBorel hm_x
      simpa only [P₂, hq', ↓reduceDIte, decide_eq_true_eq, Function.comp_apply] using hmeas
    have hmeas₁ := measurableSet_find?_eq (List.range k) P₁ hP₁
    have hmeas₂ := measurableSet_find?_eq (List.range Δ) P₂ hP₂
    cases opt with
    | none =>
      have hset : {B : BorelFinset Y | borelPortEntry GM Δ k u p B = none} =
          {B | (List.range k).find? (fun v ↦ P₁ v B) = none} ∪
            {B | (List.range Δ).find? (fun q ↦ P₂ q B) = none} := by
        ext B; simp only [borelPortEntry, hp, ↓reduceDIte, mem_ofPred_eq, mem_union]
        cases h1 : (List.range k).find? (fun v ↦ P₁ v B) <;>
          cases h2 : (List.range Δ).find? (fun q ↦ P₂ q B) <;> simp
      rw [hset]; exact (hmeas₁ none).union (hmeas₂ none)
    | some vq =>
      have hset : {B : BorelFinset Y | borelPortEntry GM Δ k u p B = some vq} =
          {B | (List.range k).find? (fun v ↦ P₁ v B) = some vq.1} ∩
            {B | (List.range Δ).find? (fun q ↦ P₂ q B) = some vq.2} := by
        ext B; simp only [borelPortEntry, hp, ↓reduceDIte, mem_ofPred_eq, mem_inter_iff]
        cases h1 : (List.range k).find? (fun v ↦ P₁ v B) <;>
          cases h2 : (List.range Δ).find? (fun q ↦ P₂ q B) <;> simp [Prod.ext_iff]
      rw [hset]; exact (hmeas₁ (some vq.1)).inter (hmeas₂ (some vq.2))
  · by_cases h : (none : Option (ℕ × ℕ)) = opt
    · rw [show {B : BorelFinset Y | borelPortEntry GM Δ k u p B = opt} = Set.univ by
        ext B; simp [borelPortEntry, hp, h]]
      exact MeasurableSet.univ
    · rw [show {B : BorelFinset Y | borelPortEntry GM Δ k u p B = opt} = ∅ by
        ext B; simp [borelPortEntry, hp, h]]
      exact MeasurableSet.empty

private lemma measurableSet_descOfBorelFinset_eq {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {GM : SimpleGraph Y} (hGM : GM.IsBorelGraph)
    {Δ q : ℕ} (hbd : ∀ x : Y, (GM.neighborSet x).encard ≤ Δ) {𝒞 : Set (Finset Y)}
    (hT : GM.IsBorelToast q 𝒞) (d : PieceDesc) :
    MeasurableSet {B : BorelFinset Y | descOfBorelFinset GM Δ 𝒞 B = d} := by
  classical
  rcases d with ⟨k, ports, subs⟩
  have hcard_meas : MeasurableSet {B : BorelFinset Y | B.card = k} :=
    measurable_borelFinsetCard (measurableSet_singleton k)
  by_cases hplen : ∃ hpk : ports.length = k, ∀ u : Fin k, (ports[u.1]'(hpk.symm ▸ u.2)).length = Δ
  · obtain ⟨hpk, hprow⟩ := hplen
    let Psub : List ℕ → BorelFinset Y → Bool := fun D B ↦
      decide (0 < D.length ∧ D.length < k ∧
        (if B.card = k then borelListSubset D B else ∅).toFinset ∈ 𝒞)
    have hPsub : ∀ D ∈ allSublistsRange k, MeasurableSet {B : BorelFinset Y | Psub D B = true} := by
      intro D hD
      obtain ⟨hDs, hDlt⟩ := mem_allSublistsRange.mp hD
      by_cases hlenD : 0 < D.length ∧ D.length < k
      · have hgm := measurable_borelListSubset_on_card (Y := Y) k hDs hDlt
        have heq : {B : BorelFinset Y | Psub D B = true} =
            (fun B ↦ if B.card = k then borelListSubset D B else ∅) ⁻¹' {B' | B'.toFinset ∈ 𝒞} := by
          ext B; simp [Psub, hlenD]
        rw [heq]; exact hgm hT.measurableSet
      · rw [show {B : BorelFinset Y | Psub D B = true} = ∅ by
          ext B
          simp only [Psub, mem_ofPred_eq, decide_eq_true_eq, mem_empty_iff_false, iff_false]
          exact fun ⟨h1, h2, _⟩ ↦ hlenD ⟨h1, h2⟩]
        exact MeasurableSet.empty
    have hset : {B : BorelFinset Y | descOfBorelFinset GM Δ 𝒞 B = (k, ports, subs)} =
        {B | B.card = k} ∩
        (⋂ u : Fin k, ⋂ p : Fin Δ,
          {B | borelPortEntry GM Δ k u.1 p.1 B =
            (ports[u.1]'(hpk.symm ▸ u.2))[p.1]'(hprow u ▸ p.2)}) ∩
        {B | (allSublistsRange k).filter (fun D ↦ Psub D B) = subs} := by
      ext B
      simp only [descOfBorelFinset, Prod.mk.injEq, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨hk, hports, hsubs⟩
        refine ⟨⟨hk, fun u p ↦ ?_⟩, ?_⟩
        · have hu_lt : u.1 < (borelPorts GM Δ B).length := by simp [borelPorts, hk, u.2]
          have hu_p : u.1 < ports.length := hpk.symm ▸ u.2
          have hrow := congrArg (fun L ↦ L[u.1]?) hports
          rw [List.getElem?_eq_getElem hu_lt, List.getElem?_eq_getElem hu_p] at hrow
          injection hrow with hrow
          have hp_lt : p.1 < ((borelPorts GM Δ B)[u.1]'hu_lt).length := by simp [borelPorts, p.2]
          have hp_p : p.1 < (ports[u.1]'hu_p).length := hprow u ▸ p.2
          have hcell := congrArg (fun L ↦ L[p.1]?) hrow
          rw [List.getElem?_eq_getElem hp_lt, List.getElem?_eq_getElem hp_p] at hcell
          injection hcell with hcell
          simpa [borelPorts, hk] using hcell
        · rw [← hsubs, borelSubs, hk]
          refine List.filter_congr fun D _ ↦ ?_; simp [Psub, hk]
      · rintro ⟨⟨hk, hcell⟩, hsubs⟩
        refine ⟨hk, ?_, ?_⟩
        · refine List.ext_getElem (by simp [borelPorts, hk, hpk]) fun u hu1 hu2 ↦ ?_
          have hu' : u < k := by simpa [borelPorts, hk] using hu1
          refine List.ext_getElem (by simp [borelPorts, hprow ⟨u, hu'⟩]) fun p hp1 hp2 ↦ ?_
          have hp' : p < Δ := by simpa [borelPorts] using hp1
          simpa [borelPorts, hk] using hcell ⟨u, hu'⟩ ⟨p, hp'⟩
        · rw [borelSubs, hk, ← hsubs]
          refine List.filter_congr fun D _ ↦ ?_; simp [Psub, hk]
    rw [hset]
    refine (hcard_meas.inter (MeasurableSet.iInter fun (u : Fin k) ↦
      MeasurableSet.iInter fun (p : Fin Δ) ↦
        measurableSet_borelPortEntry_eq hGM hbd k u.1 p.1 _)).inter
      (measurableSet_filter_eq (allSublistsRange k) Psub hPsub subs)
  · rw [show {B : BorelFinset Y | descOfBorelFinset GM Δ 𝒞 B = (k, ports, subs)} = ∅ by
      ext B
      simp only [descOfBorelFinset, Prod.mk.injEq, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hk, hports, _⟩
      refine hplen ⟨by rw [← hports]; simp [borelPorts, hk], fun u ↦ ?_⟩
      have hrow := congrArg (fun L ↦ L[u.1]?) hports
      have hu1 : u.1 < (borelPorts GM Δ B).length := by simp [borelPorts, hk, u.2]
      have hu2 : u.1 < ports.length := by rw [← hports]; exact hu1
      rw [List.getElem?_eq_getElem hu1, List.getElem?_eq_getElem hu2] at hrow
      injection hrow with hrow
      rw [← hrow]; simp [borelPorts]]
    exact MeasurableSet.empty

/-! ### Neighbor-Port Bijection, Graph Isomorphism, and Toast-Piece Validity -/

private lemma borelNeighborFn_props {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] {GM : SimpleGraph Y} {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hreg : RegGraph.IsTrulyRegularSimpleGraph Δ GM) (x : Y) :
    (GM.neighborSet x).encard ≤ Δ ∧
    (∀ p : Fin Δ, GM.Adj x (GM.borelNeighborFn Δ p x)) ∧
    Function.Injective (fun p : Fin Δ ↦ GM.borelNeighborFn Δ p x) ∧
    (∀ y : Y, GM.Adj x y → ∃ p : Fin Δ, GM.borelNeighborFn Δ p x = y) := by
  have hfin := hreg.finite_neighborSet x
  have hncard := hreg.ncard_neighborSet x
  have hencard : (GM.neighborSet x).encard = Δ := by
    rw [← hfin.cast_ncard_eq, hncard]
  have hne : (GM.neighborSet x).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.ncard_empty] at hncard; omega
  have hrange : Set.range (fun p : Fin Δ ↦ GM.borelNeighborFn Δ p x) = GM.neighborSet x :=
    GM.range_borelNeighborFn_eq_neighborSet
      (fun z ↦ by rw [← (hreg.finite_neighborSet z).cast_ncard_eq, hreg.ncard_neighborSet z]) hne
  have hadj : ∀ p : Fin Δ, GM.Adj x (GM.borelNeighborFn Δ p x) := fun p ↦ by
    have : GM.borelNeighborFn Δ p x ∈ GM.neighborSet x := hrange ▸ Set.mem_range_self p
    exact this
  have hsurj : ∀ y : Y, GM.Adj x y → ∃ p : Fin Δ, GM.borelNeighborFn Δ p x = y := fun y hy ↦ by
    have : y ∈ Set.range (fun p : Fin Δ ↦ GM.borelNeighborFn Δ p x) := hrange.symm ▸ hy
    exact this
  have hinj : Function.Injective (fun p : Fin Δ ↦ GM.borelNeighborFn Δ p x) := by
    classical
    let g : Fin Δ → hfin.toFinset :=
      fun p ↦ ⟨GM.borelNeighborFn Δ p x, hfin.mem_toFinset.mpr (hadj p)⟩
    have hg_surj : Function.Surjective g := fun ⟨y, hy⟩ ↦ by
      obtain ⟨p, hp⟩ := hsurj y (hfin.mem_toFinset.mp hy)
      exact ⟨p, Subtype.ext hp⟩
    have hg_card : Fintype.card (Fin Δ) = Fintype.card hfin.toFinset := by
      rw [Fintype.card_fin, Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ hfin, hncard]
    have hg_inj : Function.Injective g :=
      (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, hg_card⟩ |>.1
    exact fun p₁ p₂ h ↦ hg_inj (Subtype.ext h)
  exact ⟨hencard.le, hadj, hinj, hsurj⟩

private lemma getPort_descOfBorelFinset_iff {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] {GM : SimpleGraph Y} {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hreg : RegGraph.IsTrulyRegularSimpleGraph Δ GM) (𝒞 : Set (Finset Y))
    (B : BorelFinset Y) {u p v q : ℕ} (hu : u < B.card) (hp : p < Δ) :
    getPort (descOfBorelFinset GM Δ 𝒞 B).2.1 u p = some (v, q) ↔
      ∃ (_ : v < B.card) (hq : q < Δ),
        GM.borelNeighborFn Δ ⟨p, hp⟩ (finsetBorelElem u B) = finsetBorelElem v B ∧
        GM.borelNeighborFn Δ ⟨q, hq⟩ (finsetBorelElem v B) = finsetBorelElem u B := by
  classical
  have hgp : getPort (descOfBorelFinset GM Δ 𝒞 B).2.1 u p = borelPortEntry GM Δ B.card u p B := by
    have hu' : u < (descOfBorelFinset GM Δ 𝒞 B).2.1.length := by
      simp [descOfBorelFinset, borelPorts, hu]
    have hp' : p < ((descOfBorelFinset GM Δ 𝒞 B).2.1[u]'hu').length := by
      simp [descOfBorelFinset, borelPorts, hp]
    rw [getPort_eq_getElem hu' hp']; simp [descOfBorelFinset, borelPorts]
  rw [hgp]; simp only [borelPortEntry, hp, ↓reduceDIte]
  set x := finsetBorelElem u B
  set y := GM.borelNeighborFn Δ ⟨p, hp⟩ x
  constructor
  · intro h
    cases h1 : (List.range B.card).find? (fun v' ↦ decide (finsetBorelElem v' B = y)) with
    | none => rw [h1] at h; simp at h
    | some v' =>
      rw [h1] at h; dsimp only at h
      cases h2 : (List.range Δ).find? (fun q' ↦
          if hq' : q' < Δ then decide (GM.borelNeighborFn Δ ⟨q', hq'⟩ y = x) else false) with
      | none => rw [h2] at h; simp at h
      | some q' =>
        rw [h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hv : v' < B.card := List.mem_range.mp (List.mem_of_find?_eq_some h1)
        have hq : q' < Δ := List.mem_range.mp (List.mem_of_find?_eq_some h2)
        have hyv : finsetBorelElem v' B = y := by simpa using List.find?_some h1
        have hxq : GM.borelNeighborFn Δ ⟨q', hq⟩ y = x := by
          simpa [hq] using List.find?_some h2
        exact ⟨hv, hq, hyv.symm, hyv ▸ hxq⟩
  · rintro ⟨hv, hq, hyv, hxq⟩
    have h1_some :
        (List.range B.card).find? (fun v' ↦ decide (finsetBorelElem v' B = y)) = some v := by
      cases h1 : (List.range B.card).find? (fun v' ↦ decide (finsetBorelElem v' B = y)) with
      | none =>
        exact False.elim (by simpa [hyv.symm] using
          List.find?_eq_none.mp h1 v (List.mem_range.mpr hv))
      | some v' =>
        have hv' := List.mem_range.mp (List.mem_of_find?_eq_some h1)
        have heq : finsetBorelElem v' B = y := by simpa using List.find?_some h1
        rw [finsetBorelElem_inj B hv' hv (heq.trans hyv)]
    have h2_some : (List.range Δ).find? (fun q' ↦
        if hq' : q' < Δ then decide (GM.borelNeighborFn Δ ⟨q', hq'⟩ y = x) else false) =
        some q := by
      cases h2 : (List.range Δ).find? (fun q' ↦
          if hq' : q' < Δ then decide (GM.borelNeighborFn Δ ⟨q', hq'⟩ y = x) else false) with
      | none =>
        exact False.elim (by simpa [hq, hyv, hxq] using
          List.find?_eq_none.mp h2 q (List.mem_range.mpr hq))
      | some q' =>
        have hq' := List.mem_range.mp (List.mem_of_find?_eq_some h2)
        have heq : GM.borelNeighborFn Δ ⟨q', hq'⟩ y = x := by simpa [hq'] using List.find?_some h2
        have hinj := (borelNeighborFn_props hΔ hreg y).2.2.1
        have hfin : (⟨q', hq'⟩ : Fin Δ) = ⟨q, hq⟩ := hinj (heq.trans (hyv ▸ hxq).symm)
        rw [show q' = q from congrArg Fin.val hfin]
    rw [h1_some, h2_some]

private noncomputable def pieceGraphIso {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] {GM : SimpleGraph Y} {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hreg : RegGraph.IsTrulyRegularSimpleGraph Δ GM) (𝒞 : Set (Finset Y)) (C : Finset Y) :
    pieceGraph Δ (descOfBorelFinset GM Δ 𝒞 (BorelFinset.ofFinset C)) ≃g GM.induce (C : Set Y) where
  toFun u := ⟨finsetBorelElem u.1 (BorelFinset.ofFinset C),
    BorelFinset.mem_ofFinset.mp (mem_iff_exists_finsetBorelElem.mpr ⟨u.1, u.2, rfl⟩)⟩
  invFun x :=
    let h := mem_iff_exists_finsetBorelElem.mp (BorelFinset.mem_ofFinset.mpr x.2)
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  left_inv u := by
    apply Fin.ext; dsimp only; generalize_proofs h
    exact finsetBorelElem_inj (BorelFinset.ofFinset C) (Classical.choose_spec h).1 u.2
      (Classical.choose_spec h).2
  right_inv x := by
    apply Subtype.ext; dsimp only; generalize_proofs h
    exact (Classical.choose_spec h).2
  map_rel_iff' := by
    intro u v
    dsimp only
    rw [pieceGraph_adj_iff]
    let B := BorelFinset.ofFinset C
    constructor
    · intro hadj
      change GM.Adj (finsetBorelElem u.1 B) (finsetBorelElem v.1 B) at hadj
      have hne : u ≠ v := fun h ↦ hadj.ne (by rw [h])
      obtain ⟨p, hp⟩ := (borelNeighborFn_props hΔ hreg (finsetBorelElem u.1 B)).2.2.2 _ hadj
      obtain ⟨q, hq⟩ := (borelNeighborFn_props hΔ hreg (finsetBorelElem v.1 B)).2.2.2 _ hadj.symm
      refine ⟨hne, p, q, ?_, ?_⟩
      · exact (getPort_descOfBorelFinset_iff hΔ hreg 𝒞 B u.2 p.2).mpr ⟨v.2, q.2, hp, hq⟩
      · exact (getPort_descOfBorelFinset_iff hΔ hreg 𝒞 B v.2 q.2).mpr ⟨u.2, p.2, hq, hp⟩
    · rintro ⟨_, p, q, hpq, _⟩
      obtain ⟨_, _, hpy, _⟩ := (getPort_descOfBorelFinset_iff hΔ hreg 𝒞 B u.2 p.2).mp hpq
      change GM.Adj (finsetBorelElem u.1 B) (finsetBorelElem v.1 B)
      rw [← hpy]; exact (borelNeighborFn_props hΔ hreg (finsetBorelElem u.1 B)).2.1 p

private lemma validToastPiece_descOfBorelFinset {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {GM : SimpleGraph Y} {Δ l : ℕ} (hΔ : 2 ≤ Δ)
    (hacyc : GM.IsAcyclic) (hreg : RegGraph.IsTrulyRegularSimpleGraph Δ GM)
    {𝒞 : Set (Finset Y)} (hT : GM.IsToast (2 * l) 𝒞) {C : Finset Y} (hC : C ∈ 𝒞) :
    ValidToastPiece Δ l (descOfBorelFinset GM Δ 𝒞 (BorelFinset.ofFinset C)) := by
  classical
  set B := BorelFinset.ofFinset C
  set desc := descOfBorelFinset GM Δ 𝒞 B
  have hBcard : B.card = C.card := BorelFinset.card_ofFinset C
  let φ := pieceGraphIso hΔ hreg 𝒞 C
  have hconnC : (GM.induce (C : Set Y)).Connected := hT.isConnectedFinset hC
  have hneC : C.Nonempty := (hT.isConnectedFinset hC).nonempty
  have hne_fin : Nonempty (Fin desc.1) := ⟨⟨0, Finset.card_pos.mpr hneC⟩⟩
  have hconn_desc : (pieceGraph Δ desc).Connected :=
    ⟨fun u v ↦ by
      obtain ⟨w⟩ := hconnC (φ u) (φ v)
      exact ⟨(w.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply v)⟩⟩
  let fEmb : pieceGraph Δ desc ↪g GM :=
    (SimpleGraph.Embedding.induce (C : Set Y)).comp φ.toEmbedding
  have hsub_mem : ∀ D ∈ desc.2.2,
      D.Pairwise (· < ·) ∧ (∀ u ∈ D, u < B.card) ∧
      0 < D.length ∧ D.length < B.card ∧ (borelListSubset D B).toFinset ∈ 𝒞 := fun D hD ↦ by
    simp only [desc, descOfBorelFinset, borelSubs, List.mem_filter, mem_allSublistsRange,
      decide_eq_true_eq] at hD
    exact ⟨hD.1.1, hD.1.2, hD.2.1, hD.2.2.1, hD.2.2.2⟩
  refine ⟨Finset.card_pos.mpr hneC, ?_, ?_, ?_, hconn_desc, ?_,
    fun D hD ↦ (hsub_mem D hD).1, fun D hD ↦ (hsub_mem D hD).2.1,
    fun D hD ↦ (hsub_mem D hD).2.2.1, fun D hD ↦ (hsub_mem D hD).2.2.2.1, ?_, ?_⟩
  · intro u hu p hp v q hgp
    obtain ⟨hv, hq, hpy, _⟩ := (getPort_descOfBorelFinset_iff hΔ hreg 𝒞 B hu hp).mp hgp
    refine ⟨hv, hq, fun hvu ↦ ?_⟩
    have hadj := (borelNeighborFn_props hΔ hreg (finsetBorelElem u B)).2.1 ⟨p, hp⟩
    rw [hpy, hvu] at hadj; exact hadj.ne rfl
  · intro u hu p hp v q hgp
    obtain ⟨hv, hq, hpy, hqx⟩ := (getPort_descOfBorelFinset_iff hΔ hreg 𝒞 B hu hp).mp hgp
    exact (getPort_descOfBorelFinset_iff hΔ hreg 𝒞 B hv hq).mpr ⟨hu, hp, hqx, hpy⟩
  · intro u hu p₁ hp₁ p₂ hp₂ v q₁ q₂ h1 h2
    obtain ⟨_, _, hpy1, _⟩ := (getPort_descOfBorelFinset_iff hΔ hreg 𝒞 B hu hp₁).mp h1
    obtain ⟨_, _, hpy2, _⟩ := (getPort_descOfBorelFinset_iff hΔ hreg 𝒞 B hu hp₂).mp h2
    have hfin := (borelNeighborFn_props hΔ hreg (finsetBorelElem u B)).2.2.1 (hpy1.trans hpy2.symm)
    exact congrArg Fin.val hfin
  · intro u w hw
    exact hacyc (w.map fEmb.toHom) (hw.map fEmb.injective)
  · intro D hD
    obtain ⟨_, hDlt, hDpos, _, hD𝒞⟩ := hsub_mem D hD
    set C_D := (borelListSubset D B).toFinset
    have hconnD : (GM.induce (C_D : Set Y)).Connected := hT.isConnectedFinset hD𝒞
    have hD_idx : ∀ u : Fin desc.1, u ∈ idxFinset desc.1 D ↔ (φ u).1 ∈ C_D := fun u ↦ by
      simp only [mem_idxFinset, C_D, ← BorelFinset.mem_def, mem_borelListSubset]
      refine ⟨fun hu ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
      · obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hu
        exact ⟨⟨j, hj⟩, by rw [getNat_eq_getElem hj, heq]; rfl⟩
      · have hjeq := finsetBorelElem_inj B (hDlt _ (getNat_mem_of_lt j.2)) u.2 hj
        rw [← hjeq]; exact getNat_mem_of_lt j.2
    rw [isConnectedFinset_iff]
    refine ⟨?_, fun u v ↦ ?_⟩
    · obtain ⟨j0, hj0⟩ : ∃ j, j < D.length := ⟨0, hDpos⟩
      refine ⟨⟨getNat D j0, hDlt _ (getNat_mem_of_lt hj0)⟩, ?_⟩
      rw [mem_idxFinset]; exact getNat_mem_of_lt hj0
    · have huD : (φ u.1).1 ∈ C_D := (hD_idx u.1).mp u.2
      have hvD : (φ v.1).1 ∈ C_D := (hD_idx v.1).mp v.2
      obtain ⟨w⟩ := hconnD ⟨(φ u.1).1, huD⟩ ⟨(φ v.1).1, hvD⟩
      have lift : ∀ {a b : C_D} (p : (GM.induce (C_D : Set Y)).Walk a b),
          ∀ (ua ub : idxFinset desc.1 D), (φ ua.1).1 = a.1 → (φ ub.1).1 = b.1 →
            ((pieceGraph Δ desc).induce
              (idxFinset desc.1 D : Set (Fin desc.1))).Reachable ua ub := by
        intro a b p; induction p with
        | nil =>
          intro ua ub ha hb
          have heq : ua = ub := Subtype.ext (φ.injective (Subtype.ext (ha.trans hb.symm)))
          rw [heq]
        | @cons a b c hab p ih =>
          intro ua uc ha hc
          have hbC : b.1 ∈ C := by
            have hb_mem := mem_borelListSubset.mp (BorelFinset.mem_def.mpr b.2)
            obtain ⟨j, hj⟩ := hb_mem
            rw [← hj]; exact BorelFinset.mem_ofFinset.mp
              (mem_iff_exists_finsetBorelElem.mpr
                ⟨getNat D j.1, hDlt _ (getNat_mem_of_lt j.2), rfl⟩)
          let ub0 : Fin desc.1 := φ.symm ⟨b.1, hbC⟩
          have hub0_eq : (φ ub0).1 = b.1 := congrArg Subtype.val (φ.apply_symm_apply ⟨b.1, hbC⟩)
          have hub0D : ub0 ∈ idxFinset desc.1 D := (hD_idx ub0).mpr (hub0_eq.symm ▸ b.2)
          have hadj' : ((pieceGraph Δ desc).induce (idxFinset desc.1 D : Set (Fin desc.1))).Adj
              ua ⟨ub0, hub0D⟩ := by
            change (pieceGraph Δ desc).Adj ua.1 ub0
            rw [← φ.map_rel_iff]; change GM.Adj (φ ua.1).1 (φ ub0).1
            rw [ha, hub0_eq]; exact hab
          exact hadj'.reachable.trans (ih ⟨ub0, hub0D⟩ uc hub0_eq hc)
      exact lift w u v rfl rfl
  · intro D₁ hD₁ D₂ hD₂
    obtain ⟨_, hD1lt, _, _, hD1𝒞⟩ := hsub_mem D₁ hD₁
    obtain ⟨_, hD2lt, _, _, hD2𝒞⟩ := hsub_mem D₂ hD₂
    set C₁ := (borelListSubset D₁ B).toFinset
    set C₂ := (borelListSubset D₂ B).toFinset
    have hsub_iff : ∀ {E₁ E₂ : List ℕ}, (∀ u ∈ E₁, u < B.card) → (∀ u ∈ E₂, u < B.card) →
        (borelListSubset E₁ B).toFinset ⊆ (borelListSubset E₂ B).toFinset →
        ∀ u ∈ E₁, u ∈ E₂ := fun {E₁ E₂} h1lt h2lt hsub u hu ↦ by
      obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hu
      have hmem1 : finsetBorelElem u B ∈ (borelListSubset E₁ B).toFinset :=
        BorelFinset.mem_def.mp
          (mem_borelListSubset.mpr ⟨⟨j, hj⟩, by rw [getNat_eq_getElem hj, heq]⟩)
      obtain ⟨j', hj'⟩ := mem_borelListSubset.mp (BorelFinset.mem_def.mpr (hsub hmem1))
      have heq' := finsetBorelElem_inj B (h2lt _ (getNat_mem_of_lt j'.2)) (h1lt u hu) hj'
      exact heq' ▸ getNat_mem_of_lt j'.2
    by_cases hCeq : C₁ = C₂
    · exact Or.inl (hsub_iff hD1lt hD2lt hCeq.subset)
    · rcases hT.trichotomy hD1𝒞 hD2𝒞 hCeq with h12 | h21 | hdisj
      · exact Or.inl (hsub_iff hD1lt hD2lt fun x hx ↦ h12 (GM.self_subset_setBall _ _ hx))
      · exact Or.inr (Or.inl (hsub_iff hD2lt hD1lt fun x hx ↦ h21 (GM.self_subset_setBall _ _ hx)))
      · right; right; intro u v hu hv
        have hu1 : (φ u).1 ∈ C₁ := by
          obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hu
          exact BorelFinset.mem_def.mp (mem_borelListSubset.mpr
            ⟨⟨j, hj⟩, by rw [getNat_eq_getElem hj, heq]; rfl⟩)
        have hv2 : (φ v).1 ∈ C₂ := by
          obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hv
          exact BorelFinset.mem_def.mp (mem_borelListSubset.mpr
            ⟨⟨j, hj⟩, by rw [getNat_eq_getElem hj, heq]; rfl⟩)
        by_contra hlt
        push Not at hlt
        obtain ⟨w, hw⟩ := (hconn_desc u v).exists_walk_length_eq_dist
        have hed : GM.edist (φ u).1 (φ v).1 ≤ (2 * l : ℕ) := by
          have h1 : GM.edist (fEmb u) (fEmb v) ≤ (w.map fEmb.toHom).length := GM.edist_le _
          rw [Walk.length_map, hw] at h1
          exact h1.trans (by exact_mod_cast hlt.le)
        exact not_lt_of_ge hed (hdisj (φ u).1 hu1 (φ v).1 hv2)

/-! ### Nesting Consistency Across Toast Pieces -/

private lemma solvePiece_nesting_eq {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] {GM : SimpleGraph Y} {Δ l : ℕ} (hΔ : 2 ≤ Δ) (hacyc : GM.IsAcyclic)
    (hreg : RegGraph.IsTrulyRegularSimpleGraph Δ GM) {𝒞 : Set (Finset Y)}
    (hT : GM.IsToast (2 * l) 𝒞) {Λ : Type*} [Fintype Λ] {P : LCL Δ Λ}
    {V' : Set (Multiset Λ)} (hV'ne : V'.Nonempty) (hV' : IsLFullSet hΔ P l V')
    (eΛ : Λ ≃ Fin (Fintype.card Λ)) {D C : Finset Y} (hD : D ∈ 𝒞) (hC : C ∈ 𝒞) (hDC : D ⊆ C)
    {x : Y} {j u : ℕ} (hj : j < D.card) (hu : u < C.card)
    (hxD : finsetBorelElem j (BorelFinset.ofFinset D) = x)
    (hxC : finsetBorelElem u (BorelFinset.ofFinset C) = x) (p : Fin Δ) :
    getNat (solvePiece Δ (Fintype.card Λ) (validVertsList (Δ := Δ) eΛ V') (validEdgesList eΛ P)
      (descOfBorelFinset GM Δ 𝒞 (BorelFinset.ofFinset C))) (u * Δ + p.1) =
    getNat (solvePiece Δ (Fintype.card Λ) (validVertsList (Δ := Δ) eΛ V') (validEdgesList eΛ P)
      (descOfBorelFinset GM Δ 𝒞 (BorelFinset.ofFinset D))) (j * Δ + p.1) := by
  classical
  set BC := BorelFinset.ofFinset C
  set BD := BorelFinset.ofFinset D
  set descC := descOfBorelFinset GM Δ 𝒞 BC
  set descD := descOfBorelFinset GM Δ 𝒞 BD
  by_cases hEq : D = C
  · subst hEq
    have hju : u = j := finsetBorelElem_inj BC hu hj (hxC.trans hxD.symm)
    rw [hju]
  · have hlt_card : D.card < C.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hDC, hEq⟩)
    let I_D : List ℕ := (List.range C.card).filter fun i ↦ decide (finsetBorelElem i BC ∈ D)
    have hID_sorted : I_D.Pairwise (· < ·) :=
      List.Pairwise.filter _ (List.pairwise_lt_range)
    have hID_lt : ∀ i ∈ I_D, i < BC.card := fun i hi ↦ by
      rw [BorelFinset.card_ofFinset]; exact List.mem_range.mp (List.mem_filter.mp hi).1
    have hID_set : (borelListSubset I_D BC).toFinset = D := by
      ext y; simp only [← BorelFinset.mem_def, mem_borelListSubset]
      constructor
      · rintro ⟨i, rfl⟩
        have hmem := getNat_mem_of_lt i.2
        exact of_decide_eq_true (List.mem_filter.mp hmem).2
      · intro hyD
        obtain ⟨i, hi, rfl⟩ :=
          mem_iff_exists_finsetBorelElem.mp (BorelFinset.mem_ofFinset.mpr (hDC hyD))
        have hi_mem : i ∈ I_D := List.mem_filter.mpr
          ⟨List.mem_range.mpr (by simpa [BC] using hi), decide_eq_true hyD⟩
        obtain ⟨r, hr, heq⟩ := List.getElem_of_mem hi_mem
        exact ⟨⟨r, hr⟩, by rw [getNat_eq_getElem hr, heq]⟩
    have hID_props := card_and_elem_borelListSubset hID_sorted hID_lt
    have hID_len : I_D.length = D.card := by
      rw [← hID_props.1, BorelFinset.card_def, hID_set]
    have hID_elem : ∀ (r : ℕ) (hr : r < D.card),
        finsetBorelElem r BD = finsetBorelElem (getNat I_D r) BC := fun r hr ↦ by
      have hBDeq : BD = borelListSubset I_D BC := by
        rw [← BorelFinset.ofFinset_toFinset (borelListSubset I_D BC), hID_set]
      rw [hBDeq]; exact hID_props.2 r (hID_len.symm ▸ hr)
    have hID_mem : I_D ∈ descC.2.2 := by
      simp only [descC, descOfBorelFinset, borelSubs, List.mem_filter, mem_allSublistsRange,
        decide_eq_true_eq]
      exact ⟨⟨hID_sorted, hID_lt⟩,
        hID_len.symm ▸ Finset.card_pos.mpr (hT.isConnectedFinset hD).nonempty,
        by rw [hID_len, BorelFinset.card_ofFinset]; exact hlt_card, hID_set.symm ▸ hD⟩
    have hvalidC : ValidToastPiece Δ l descC :=
      validToastPiece_descOfBorelFinset hΔ hacyc hreg hT hC
    have hspecC := solvePiece_spec hΔ hV'ne hV' eΛ hvalidC
    have hrestr_eq : solvePiece Δ (Fintype.card Λ) (validVertsList (Δ := Δ) eΛ V')
        (validEdgesList eΛ P) (restrictDesc Δ descC I_D) =
        solvePiece Δ (Fintype.card Λ) (validVertsList (Δ := Δ) eΛ V')
        (validEdgesList eΛ P) descD := by
      refine solvePiece_congr_subs
        (by rw [restrictDesc_fst]
            simpa [descD, descOfBorelFinset, BD, BorelFinset.card_ofFinset] using hID_len) ?_ ?_
      · refine List.ext_getElem (by
          rw [restrictDesc_ports_length]
          simp [descD, descOfBorelFinset, borelPorts, BD, BorelFinset.card_ofFinset, hID_len])
          fun r hr1 hr2 ↦ ?_
        have hr : r < D.card := by simpa [hID_len] using hr1
        refine List.ext_getElem (by
          rw [restrictDesc_ports_row_length]; simp [descD, descOfBorelFinset, borelPorts])
          fun q hq1 hq2 ↦ ?_
        have hq : q < Δ := by simpa using hq1
        rw [← getPort_eq_getElem hr1 hq1, ← getPort_eq_getElem hr2 hq2]
        refine Option.ext fun vq ↦ ?_
        rw [getPort_restrictDesc_iff hID_sorted (hID_len.symm ▸ hr) hq,
          getPort_descOfBorelFinset_iff hΔ hreg 𝒞 BD (by simpa [BD] using hr) hq]
        constructor
        · rintro ⟨hv, hgp⟩
          have hvu : getNat I_D r < BC.card := hID_lt _ (getNat_mem_of_lt (hID_len.symm ▸ hr))
          obtain ⟨_, hq2', hpy, hqx⟩ := (getPort_descOfBorelFinset_iff hΔ hreg 𝒞 BC hvu hq).mp hgp
          have hvD : vq.1 < D.card := hID_len ▸ hv
          refine ⟨by simpa [BD] using hvD, hq2', ?_, ?_⟩
          · rw [hID_elem r hr, hID_elem vq.1 hvD]; exact hpy
          · rw [hID_elem r hr, hID_elem vq.1 hvD]; exact hqx
        · rintro ⟨hv, hq2', hpy, hqx⟩
          have hvD : vq.1 < D.card := by simpa [BD] using hv
          refine ⟨hID_len.symm ▸ hvD, (getPort_descOfBorelFinset_iff hΔ hreg 𝒞 BC
            (hID_lt _ (getNat_mem_of_lt (hID_len.symm ▸ hr))) hq).mpr
            ⟨hID_lt _ (getNat_mem_of_lt (hID_len.symm ▸ hvD)), hq2', ?_, ?_⟩⟩
          · rw [← hID_elem r hr, ← hID_elem vq.1 hvD]; exact hpy
          · rw [← hID_elem r hr, ← hID_elem vq.1 hvD]; exact hqx
      · intro S
        rw [mem_restrictDesc_subs]
        simp only [descC, descD, descOfBorelFinset, borelSubs, List.mem_filter,
          mem_allSublistsRange, decide_eq_true_eq]
        constructor
        · rintro ⟨E, ⟨⟨hEs, hElt⟩, hEpos, _, hE𝒞⟩, hElen, hED, rfl⟩
          have hre_sorted : (reindexSub I_D E).Pairwise (· < ·) := reindexSub_sorted
          have hre_lt : ∀ r ∈ reindexSub I_D E, r < BD.card := fun r hr ↦ by
            rw [BorelFinset.card_ofFinset, ← hID_len]; exact (mem_reindexSub.mp hr).1
          have hre_len := length_reindexSub hID_sorted hEs hED
          have hre_set : (borelListSubset (reindexSub I_D E) BD).toFinset =
              (borelListSubset E BC).toFinset := by
            ext y; simp only [← BorelFinset.mem_def, mem_borelListSubset]
            constructor
            · rintro ⟨r, rfl⟩
              have hrE : r.1 < E.length := hre_len ▸ r.2
              have hr_lt : getNat (reindexSub I_D E) r.1 < D.card :=
                hID_len ▸ (mem_reindexSub.mp (getNat_mem_of_lt r.2)).1
              rw [hID_elem _ hr_lt, getNat_reindexSub hID_sorted hEs hED hrE]
              exact ⟨⟨r.1, hrE⟩, rfl⟩
            · rintro ⟨r, rfl⟩
              have hr_re : r.1 < (reindexSub I_D E).length := hre_len.symm ▸ r.2
              refine ⟨⟨r.1, hr_re⟩, ?_⟩
              have hr_lt : getNat (reindexSub I_D E) r.1 < D.card :=
                hID_len ▸ (mem_reindexSub.mp (getNat_mem_of_lt hr_re)).1
              rw [hID_elem _ hr_lt, getNat_reindexSub hID_sorted hEs hED r.2]
          exact ⟨⟨hre_sorted, hre_lt⟩, hre_len.symm ▸ hEpos,
            by rw [hre_len, BorelFinset.card_ofFinset, ← hID_len]; exact hElen, hre_set.symm ▸ hE𝒞⟩
        · rintro ⟨⟨hSs, hSlt⟩, hSpos, hSstrict, hS𝒞⟩
          let E : List ℕ := S.map (getNat I_D)
          have hID_mono : ∀ {a b}, a < b → b < I_D.length → getNat I_D a < getNat I_D b :=
            fun {a b} hab hb ↦ by
              rw [getNat_eq_getElem (hab.trans hb), getNat_eq_getElem hb]
              exact List.pairwise_iff_getElem.mp hID_sorted a b (hab.trans hb) hb hab
          have hEs : E.Pairwise (· < ·) := List.pairwise_map.mpr
            (hSs.imp_of_mem fun {a b} ha hb hab ↦
              hID_mono hab (hID_len.symm ▸ by simpa [BD] using hSlt b hb))
          have hED : ∀ w ∈ E, w ∈ I_D := fun w hw ↦ by
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
            exact getNat_mem_of_lt (hID_len.symm ▸ by simpa [BD] using hSlt r hr)
          have hElt : ∀ w ∈ E, w < BC.card := fun w hw ↦ hID_lt w (hED w hw)
          have hEset : (borelListSubset E BC).toFinset = (borelListSubset S BD).toFinset := by
            ext y; simp only [← BorelFinset.mem_def, mem_borelListSubset]
            constructor
            · rintro ⟨r, rfl⟩
              have hrS : r.1 < S.length := by simpa [E] using r.2
              refine ⟨⟨r.1, hrS⟩, ?_⟩
              have hr_lt : getNat S r.1 < D.card := by
                simpa [BD] using hSlt _ (getNat_mem_of_lt hrS)
              rw [hID_elem _ hr_lt, getNat_eq_getElem r.2, List.getElem_map,
                ← getNat_eq_getElem hrS]
            · rintro ⟨r, rfl⟩
              have hrE : r.1 < E.length := by simp [E, r.2]
              refine ⟨⟨r.1, hrE⟩, ?_⟩
              have hr_lt : getNat S r.1 < D.card := by
                simpa [BD] using hSlt _ (getNat_mem_of_lt r.2)
              rw [getNat_eq_getElem hrE, List.getElem_map, ← getNat_eq_getElem r.2,
                ← hID_elem _ hr_lt]
          have hre_eq : reindexSub I_D E = S := by
            refine list_eq_of_pairwise_lt_of_mem_iff reindexSub_sorted hSs fun r ↦ ?_
            rw [mem_reindexSub]
            constructor
            · rintro ⟨hr, hmem⟩
              obtain ⟨r', hr', heq⟩ := List.mem_map.mp hmem
              have hr'_lt : r' < I_D.length := hID_len.symm ▸ by simpa [BD] using hSlt r' hr'
              have : r' = r := by
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with h1 | h2
                · exact Nat.ne_of_lt (hID_mono h1 hr) heq
                · exact Nat.ne_of_gt (hID_mono h2 hr'_lt) heq
              exact this ▸ hr'
            · intro hrS
              have hr_lt : r < I_D.length := hID_len.symm ▸ by simpa [BD] using hSlt r hrS
              exact ⟨hr_lt, List.mem_map.mpr ⟨r, hrS, rfl⟩⟩
          refine ⟨E, ⟨⟨hEs, hElt⟩, by simp [E, hSpos],
            by rw [List.length_map, BorelFinset.card_ofFinset]
               exact (by simpa [BD] using hSstrict : S.length < D.card).trans hlt_card,
            hEset.symm ▸ hS𝒞⟩,
            by rw [List.length_map, hID_len]; simpa [BD] using hSstrict, hED, hre_eq⟩
    have hu_eq : getNat I_D j = u :=
      finsetBorelElem_inj BC (hID_lt _ (getNat_mem_of_lt (hID_len.symm ▸ hj)))
        (by simpa [BC] using hu) ((hID_elem j hj).symm.trans (hxD.trans hxC.symm))
    rw [← hu_eq, hspecC.2.2.2 I_D hID_mem j (hID_len.symm ▸ hj) p.1 p.2, hrestr_eq]

/-! ### Main Theorem: Full LCLs Belong to `BAIRE` -/

/-- Every full LCL on `Δ`-regular trees (`Δ ≥ 2`) belongs to `BAIRE` (`[G+_trees]`
Proposition 6.4): off a `G`-invariant meager Borel set `M`, the induced graph `G.induce Mᶜ`
admits a Borel `(2 * l)`-toast whose pieces are deterministically colored bottom-up by
`solvePiece`. -/
theorem inBAIRE_of_isFull {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} [Finite Λ] {P : LCL Δ Λ}
    (h : IsFull hΔ P) : InBAIRE P := by
  classical
  have : Fintype Λ := Fintype.ofFinite Λ
  obtain ⟨l, V', hV'ne, hV'⟩ := (isFull_iff hΔ P).mp h
  have hV'sub : V' ⊆ P.V := ((isLFullSet_iff hΔ P l V').mp hV').2.1
  have hΛ_pos : 0 < Fintype.card Λ := by
    obtain ⟨M₀, hM₀⟩ := hV'ne
    have hcard := P.V_card M₀ (hV'sub hM₀)
    obtain ⟨c₀, _⟩ := Multiset.exists_mem_of_ne_zero (s := M₀)
      fun hemp ↦ by rw [hemp] at hcard; simp at hcard; omega
    exact Fintype.card_pos_iff.mpr ⟨c₀⟩
  let eΛ : Λ ≃ Fin (Fintype.card Λ) := Fintype.equivFin Λ
  let m := Fintype.card Λ
  let vL := validVertsList (Δ := Δ) eΛ V'
  let eL := validEdgesList eΛ P
  rw [inBAIRE_iff]
  intro X _ _ _ _ G hacyc hreg hG
  have hbd : G.HasBoundedDegree Δ := fun x ↦ by
    rw [← (hreg.finite_neighborSet x).cast_ncard_eq, hreg.ncard_neighborSet x]
  obtain ⟨M, hM, 𝒞, hM_meagre, hM_inv, hT⟩ :=
    hG.exists_meagre_invariant_isBorelToast hbd (2 * l)
  have hregM : RegGraph.IsTrulyRegularSimpleGraph Δ (G.induce Mᶜ) := by
    rw [RegGraph.isTrulyRegularSimpleGraph_iff]
    intro x
    have himg : Subtype.val '' ((G.induce Mᶜ).neighborSet x) = G.neighborSet x.1 := by
      ext z; simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Subtype.exists]
      refine ⟨fun ⟨y, _, hy, heq⟩ ↦ heq ▸ hy, fun hz ↦
        ⟨z, (hM_inv.compl hz).mp x.2, hz, rfl⟩⟩
    have hfin : ((G.induce Mᶜ).neighborSet x).Finite :=
      Set.Finite.of_finite_image (himg.symm ▸ hreg.finite_neighborSet x.1)
        Subtype.val_injective.injOn
    have hncard : ((G.induce Mᶜ).neighborSet x).ncard = Δ := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, hreg.ncard_neighborSet x.1]
    exact ⟨hfin, hncard⟩
  refine ⟨M, hM, hM_meagre, hM_inv, hregM, ?_⟩
  by_cases hne : Nonempty (↥Mᶜ)
  · let Y := ↥Mᶜ
    have hSB : StandardBorelSpace Y := (MeasurableEmbedding.subtype_coe hM.compl).standardBorel
    set GM := G.induce Mᶜ
    have hGM_borel : GM.IsBorelGraph := hG.induce Mᶜ
    have hGM_acyc : GM.IsAcyclic := fun u w hw ↦
      hacyc (w.map (SimpleGraph.Embedding.induce Mᶜ).toHom) (hw.map Subtype.val_injective)
    have hbdM : ∀ x : Y, (GM.neighborSet x).encard ≤ Δ :=
      fun x ↦ (borelNeighborFn_props hΔ hregM x).1
    let colorOfDesc : PieceDesc → ℕ → Fin Δ → Λ := fun d i p ↦
      let c := getNat (solvePiece Δ m vL eL d) (i * Δ + p.1)
      if hc : c < m then eΛ.symm ⟨c, hc⟩ else eΛ.symm ⟨0, hΛ_pos⟩
    let c : RegGraph.DirectedEdge GM → Λ := fun e ↦
      let x := e.1.1; let y := e.1.2
      let B := BorelFinset.ofFinset (hT.minPiece x)
      let i := Classical.choose (mem_iff_exists_finsetBorelElem.mp
        (BorelFinset.mem_ofFinset.mpr (hT.minPiece_spec x).2.1))
      let p := Classical.choose ((borelNeighborFn_props hΔ hregM x).2.2.2 y e.2)
      colorOfDesc (descOfBorelFinset GM Δ 𝒞 B) i p
    have hc_eq : ∀ (x y : Y) (hxy : GM.Adj x y) (i : ℕ) (hi : i < (hT.minPiece x).card)
        (hxi : finsetBorelElem i (BorelFinset.ofFinset (hT.minPiece x)) = x)
        (p : Fin Δ) (hp : GM.borelNeighborFn Δ p x = y),
        c ⟨(x, y), hxy⟩ = colorOfDesc
          (descOfBorelFinset GM Δ 𝒞 (BorelFinset.ofFinset (hT.minPiece x))) i p := by
      intro x y hxy i hi hxi p hp
      dsimp only [c]; generalize_proofs _ hmem hex
      have hi_eq : Classical.choose hmem = i :=
        finsetBorelElem_inj (BorelFinset.ofFinset (hT.minPiece x)) (Classical.choose_spec hmem).1
          (by simpa using hi) ((Classical.choose_spec hmem).2.trans hxi.symm)
      have hp_eq : Classical.choose hex = p :=
        (borelNeighborFn_props hΔ hregM x).2.2.1 ((Classical.choose_spec hex).trans hp.symm)
      rw [hi_eq, hp_eq]
    refine ⟨c, ?_, ?_⟩
    · rw [isBorelColoring_iff]
      intro σ
      have hset : {q : Y × Y | ∃ h : GM.Adj q.1 q.2, c ⟨q, h⟩ = σ} =
          ⋃ (d : PieceDesc) (i : ℕ) (p : Fin Δ) (_ : i < d.1) (_ : colorOfDesc d i p = σ),
            ({q : Y × Y | descOfBorelFinset GM Δ 𝒞 (BorelFinset.ofFinset (hT.minPiece q.1)) = d} ∩
             {q : Y × Y | finsetBorelElem i (BorelFinset.ofFinset (hT.minPiece q.1)) = q.1} ∩
             {q : Y × Y | GM.borelNeighborFn Δ p q.1 = q.2}) := by
        ext ⟨x, y⟩
        simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
        constructor
        · rintro ⟨hxy, rfl⟩
          obtain ⟨i, hi, hxi⟩ := mem_iff_exists_finsetBorelElem.mp
            (BorelFinset.mem_ofFinset.mpr (hT.minPiece_spec x).2.1)
          obtain ⟨p, hp⟩ := (borelNeighborFn_props hΔ hregM x).2.2.2 y hxy
          refine ⟨descOfBorelFinset GM Δ 𝒞 (BorelFinset.ofFinset (hT.minPiece x)), i, p,
            hi, (hc_eq x y hxy i (by simpa using hi) hxi p hp).symm, ⟨rfl, hxi⟩, hp⟩
        · rintro ⟨d, i, p, hi, hcol, ⟨hd, hxi⟩, hp⟩
          have hxy : GM.Adj x y := hp ▸ (borelNeighborFn_props hΔ hregM x).2.1 p
          refine ⟨hxy, ?_⟩
          have hi' : i < (hT.minPiece x).card := by
            have := congrArg Prod.fst hd; simp [descOfBorelFinset] at this; omega
          rw [hc_eq x y hxy i hi' hxi p hp, hd, hcol]
      rw [hset]
      refine MeasurableSet.iUnion fun d ↦ MeasurableSet.iUnion fun i ↦
        MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ ?_
      have hmin : Measurable (fun q : Y × Y ↦ BorelFinset.ofFinset (hT.minPiece q.1)) :=
        hT.measurable_ofFinset_minPiece.comp measurable_fst
      refine ((hmin (measurableSet_descOfBorelFinset_eq hGM_borel hbdM hT d)).inter ?_).inter ?_
      · exact ((measurable_finsetBorelElem i).comp hmin).measurableSet_eq_of_standardBorel
          measurable_fst
      · exact ((hGM_borel.measurable_borelNeighborFn hbdM p).comp
          measurable_fst).measurableSet_eq_of_standardBorel measurable_snd
    · rw [LCL.isSimpleGraphColoring_iff]
      refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
      · obtain ⟨i, hi, hxi⟩ := mem_iff_exists_finsetBorelElem.mp
          (BorelFinset.mem_ofFinset.mpr (hT.minPiece_spec x).2.1)
        have hi' : i < (hT.minPiece x).card := by simpa using hi
        rw [LCL.sgVertexColors_eq_map_of_bij GM hregM c x
          (fun p : Fin Δ ↦ GM.borelNeighborFn Δ p x)
          (borelNeighborFn_props hΔ hregM x).2.1
          (borelNeighborFn_props hΔ hregM x).2.2.1 (Fintype.card_fin Δ)]
        have hvalid := validToastPiece_descOfBorelFinset hΔ hGM_acyc hregM hT.isToast
          (hT.minPiece_spec x).1
        obtain ⟨_, _, ⟨hlt, hV, _⟩, _⟩ := solvePiece_spec hΔ hV'ne hV' eΛ hvalid
        have hmap_eq : ((Finset.univ : Finset (Fin Δ)).val.map
            fun p ↦ c ⟨(x, GM.borelNeighborFn Δ p x), (borelNeighborFn_props hΔ hregM x).2.1 p⟩) =
            ((Finset.univ : Finset (Fin Δ)).val.map
              fun p ↦ eΛ.symm ⟨getNat (solvePiece Δ m vL eL
                (descOfBorelFinset GM Δ 𝒞 (BorelFinset.ofFinset (hT.minPiece x)))) (i * Δ + p.1),
                hlt ⟨i, hi⟩ p⟩) := by
          refine Multiset.map_congr rfl fun p _ ↦ ?_
          rw [hc_eq x _ _ i hi' hxi p rfl]
          dsimp only [colorOfDesc, m, vL, eL]
          split_ifs with hlt'
          · rfl
          · exact absurd (hlt ⟨i, hi⟩ p) hlt'
        rw [hmap_eq]; exact hV'sub (hV ⟨i, hi⟩)
      · obtain ⟨C, hC, hxC, hyC⟩ := hT.isToast.exists_mem_of_reachable hxy.reachable
        have hsub_x : hT.minPiece x ⊆ C := (hT.minPiece_spec x).2.2 C hC hxC
        have hsub_y : hT.minPiece y ⊆ C := (hT.minPiece_spec y).2.2 C hC hyC
        obtain ⟨ix, hix, hxix⟩ := mem_iff_exists_finsetBorelElem.mp
          (BorelFinset.mem_ofFinset.mpr (hT.minPiece_spec x).2.1)
        obtain ⟨iy, hiy, hyiy⟩ := mem_iff_exists_finsetBorelElem.mp
          (BorelFinset.mem_ofFinset.mpr (hT.minPiece_spec y).2.1)
        obtain ⟨ux, hux, hxux⟩ :=
          mem_iff_exists_finsetBorelElem.mp (BorelFinset.mem_ofFinset.mpr hxC)
        obtain ⟨uy, huy, hyuy⟩ :=
          mem_iff_exists_finsetBorelElem.mp (BorelFinset.mem_ofFinset.mpr hyC)
        obtain ⟨p, hp⟩ := (borelNeighborFn_props hΔ hregM x).2.2.2 y hxy
        obtain ⟨q, hq⟩ := (borelNeighborFn_props hΔ hregM y).2.2.2 x hxy.symm
        have hvalidC := validToastPiece_descOfBorelFinset hΔ hGM_acyc hregM hT.isToast hC
        obtain ⟨_, _, ⟨hltC, _, hEC⟩, _⟩ := solvePiece_spec hΔ hV'ne hV' eΛ hvalidC
        have hnest_x := solvePiece_nesting_eq hΔ hGM_acyc hregM hT.isToast hV'ne hV' eΛ
          (hT.minPiece_spec x).1 hC hsub_x (by simpa using hix) (by simpa using hux) hxix hxux p
        have hnest_y := solvePiece_nesting_eq hΔ hGM_acyc hregM hT.isToast hV'ne hV' eΛ
          (hT.minPiece_spec y).1 hC hsub_y (by simpa using hiy) (by simpa using huy) hyiy hyuy q
        have hgp : getPort (descOfBorelFinset GM Δ 𝒞 (BorelFinset.ofFinset C)).2.1 ux p.1 =
            some (uy, q.1) :=
          (getPort_descOfBorelFinset_iff hΔ hregM 𝒞 (BorelFinset.ofFinset C) hux p.2).mpr
            ⟨huy, q.2, by rw [hxux, hyuy]; exact hp, by rw [hxux, hyuy]; exact hq⟩
        have hcx : c ⟨(x, y), hxy⟩ = eΛ.symm ⟨getNat (solvePiece Δ m vL eL
            (descOfBorelFinset GM Δ 𝒞 (BorelFinset.ofFinset C))) (ux * Δ + p.1),
            hltC ⟨ux, hux⟩ p⟩ := by
          rw [hc_eq x y hxy ix (by simpa using hix) hxix p hp]
          dsimp only [colorOfDesc, m, vL, eL]
          rw [← hnest_x]
          split_ifs with hlt'
          · rfl
          · exact absurd (hltC ⟨ux, hux⟩ p) hlt'
        have hcy : c ⟨(y, x), hxy.symm⟩ = eΛ.symm ⟨getNat (solvePiece Δ m vL eL
            (descOfBorelFinset GM Δ 𝒞 (BorelFinset.ofFinset C))) (uy * Δ + q.1),
            hltC ⟨uy, huy⟩ q⟩ := by
          rw [hc_eq y x hxy.symm iy (by simpa using hiy) hyiy q hq]
          dsimp only [colorOfDesc, m, vL, eL]
          rw [← hnest_y]
          split_ifs with hlt'
          · rfl
          · exact absurd (hltC ⟨uy, huy⟩ q) hlt'
        rw [hcx, hcy]
        exact hEC ⟨ux, hux⟩ ⟨uy, huy⟩ p q hgp
  · refine ⟨fun e ↦ False.elim (hne ⟨e.1.1⟩), ?_, ?_⟩
    · rw [isBorelColoring_iff]; intro σ
      rw [show {p : ↑Mᶜ × ↑Mᶜ | ∃ h : (G.induce Mᶜ).Adj p.1 p.2,
          False.elim (hne ⟨p.1⟩) = σ} = ∅ by
        ext p; exact ⟨fun _ ↦ False.elim (hne ⟨p.1⟩), False.elim⟩]
      exact MeasurableSet.empty
    · rw [LCL.isSimpleGraphColoring_iff]
      exact ⟨fun x ↦ False.elim (hne ⟨x⟩), fun x _ _ ↦ False.elim (hne ⟨x⟩)⟩

end Papers.arxiv_2208_06689
