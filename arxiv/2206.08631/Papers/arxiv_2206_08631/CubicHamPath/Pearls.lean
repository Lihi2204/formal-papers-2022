module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Computing Optimal Linear Diagrams", arXiv:2206.08631, https://arxiv.org/abs/2206.08631.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08631.CubicHamPath.Construction
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card

/-!
# Vertex Label Injectivity and Pearl-Chain Invariants

This module proves injectivity of the flat vertex encoding (`vS`, `vCapS`, `vT`, `vCapT`, `vJO`,
`vJI`, `vCL`, `vXOR`), structural invariants of `pearlList φ` (bijection with all `3 * φ.length`
clause-slot positions, boundary `hasPrev`/`hasNext` values, variable block contiguity), and
membership characterizations for `validCubicVertices φ` and `validCubicEdges φ`.

## Main definitions

- `WellFormedPos3`: syntactic well-formedness and nonemptiness of a positive exact-3-CNF formula.
- `validCubicGraph`: the `Cslib.Complexity.Graph` built by `validCubicVertices` and
  `validCubicEdges`.
- `occVar`, `allOccs`: literal variable lookup and enumeration of all `(ci, si)` pairs.

## Main results

- `pearlList_length`, `pearlList_occ_bijection`, `pearlList_hasPrev_zero`,
  `pearlList_hasNext_last`, `pearlList_step_properties`, `pearlList_sameVar_chain`.
- `mem_validCubicVertices_iff`, `mem_validCubicEdges_iff`.
-/

public section

namespace Papers.arxiv_2206_08631

open Cslib.Complexity Cslib.Logic.PL

/-- Well-formed nonempty formula for `PositiveOneInExactThreeSAT`. -/
@[expose] def WellFormedPos3 (φ : CNF ℕ) : Prop :=
  posExactThreeCheck φ = true ∧ φ ≠ []

/-- The gadget graph built for a nonempty well-formed `PositiveOneInExactThreeSAT` formula. -/
@[expose] def validCubicGraph (φ : CNF ℕ) : Graph :=
  ⟨validCubicVertices φ, validCubicEdges φ⟩

/-- The variable occurring at clause `ci`, slot `si` of `φ`. -/
@[expose] def occVar (φ : CNF ℕ) (ci si : ℕ) : ℕ :=
  ((φ.getD ci []).getD si (0, true)).1

/-- List of all clause-slot pairs `(ci, si)` (`ci < φ.length`, `si ∈ {0, 1, 2}`). -/
@[expose] def allOccs (φ : CNF ℕ) : List (ℕ × ℕ) :=
  (List.range φ.length).flatMap fun ci ↦ [0, 1, 2].map fun si ↦ (ci, si)

/-! ### General `flatMap` indexing helpers -/

private def flatMapOffset {α β : Type*} (L : List α) (f : α → List β) (i : ℕ) : ℕ :=
  ((L.take i).map fun a ↦ (f a).length).sum

private theorem flatMapOffset_succ {α β : Type*} (L : List α) (f : α → List β)
    {i : ℕ} (hi : i < L.length) :
    flatMapOffset L f (i + 1) = flatMapOffset L f i + (f L[i]).length := by
  unfold flatMapOffset
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]

private theorem flatMapOffset_mono {α β : Type*} (L : List α) (f : α → List β)
    {i j : ℕ} (hij : i ≤ j) : flatMapOffset L f i ≤ flatMapOffset L f j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega)
      by_cases hj : j < L.length
      · rw [flatMapOffset_succ L f hj]; omega
      · have htake : L.take (j + 1) = L.take j := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        simpa [flatMapOffset, htake] using h1

private theorem flatMap_getElem_offset {α β : Type*} (L : List α) (f : α → List β)
    {i k : ℕ} (hi : i < L.length) (hk : k < (f L[i]).length) :
    ∃ hlt : flatMapOffset L f i + k < (L.flatMap f).length,
      (L.flatMap f)[flatMapOffset L f i + k]'hlt = (f L[i])[k]'hk := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    cases i with
    | zero =>
      have hk' : k < (f a).length := by simpa using hk
      refine ⟨?_, ?_⟩
      · simp only [flatMapOffset, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
          List.flatMap_cons, List.length_append]
        omega
      · simp only [flatMapOffset, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
          List.flatMap_cons, List.getElem_cons_zero]
        exact List.getElem_append_left hk'
    | succ i =>
      have hi' : i < L.length := by simpa using hi
      have hk' : k < (f L[i]).length := by simpa using hk
      obtain ⟨hlt, hget⟩ := ih hi' hk'
      have hoff : flatMapOffset (a :: L) f (i + 1) = (f a).length + flatMapOffset L f i := by
        simp [flatMapOffset]
      refine ⟨?_, ?_⟩
      · simp only [List.flatMap_cons, List.length_append, hoff]; omega
      · simp only [List.flatMap_cons, hoff, Nat.add_assoc]
        rw [List.getElem_append_right (by omega)]
        simpa [Nat.add_sub_cancel_left] using hget

private theorem flatMap_index_decomp {α β : Type*} (L : List α) (f : α → List β)
    {p : ℕ} (hp : p < (L.flatMap f).length) :
    ∃ (i : ℕ) (hi : i < L.length) (k : ℕ) (_ : k < (f L[i]).length),
      p = flatMapOffset L f i + k := by
  induction L generalizing p with
  | nil => simp at hp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.length_append] at hp
    by_cases hlt : p < (f a).length
    · exact ⟨0, by simp, p, hlt, by simp [flatMapOffset]⟩
    · obtain ⟨i, hi, k, hk, heq⟩ := ih (p := p - (f a).length) (by omega)
      refine ⟨i + 1, by simpa using hi, k, by simpa using hk, ?_⟩
      simp only [flatMapOffset, List.take_succ_cons, List.map_cons, List.sum_cons]
      have : flatMapOffset L f i = ((L.take i).map fun x ↦ (f x).length).sum := rfl
      omega

/-! ### Structural properties of `allOccs`, `varOccs`, and `pearlList` -/

theorem WellFormedPos3.length_pos {φ : CNF ℕ} (hWF : WellFormedPos3 φ) : 0 < φ.length :=
  List.length_pos_iff.2 hWF.2

theorem WellFormedPos3.clause_length {φ : CNF ℕ} (hWF : WellFormedPos3 φ)
    {ci : ℕ} (hci : ci < φ.length) : φ[ci].length = 3 :=
  ((posExactThreeCheck_eq_true_iff φ).1 hWF.1).1 φ[ci] (List.getElem_mem hci) |>.1

theorem WellFormedPos3.clause_nodup {φ : CNF ℕ} (hWF : WellFormedPos3 φ)
    {ci : ℕ} (hci : ci < φ.length) : (φ[ci].map Prod.fst).Nodup :=
  ((posExactThreeCheck_eq_true_iff φ).1 hWF.1).1 φ[ci] (List.getElem_mem hci) |>.2

theorem WellFormedPos3.lit_pos {φ : CNF ℕ} (hWF : WellFormedPos3 φ)
    {ci si : ℕ} (hci : ci < φ.length) (hsi : si < 3) :
    (φ[ci][si]'(by rw [hWF.clause_length hci]; exact hsi)).2 = true := by
  have hpos := ((posExactThreeCheck_eq_true_iff φ).1 hWF.1).2
  exact (OneSAT.positiveCheck_iff φ).1 hpos φ[ci] (List.getElem_mem hci)
    (φ[ci][si]'(by rw [hWF.clause_length hci]; exact hsi)) (List.getElem_mem _)

theorem occVar_eq_getElem {φ : CNF ℕ} (hWF : WellFormedPos3 φ)
    {ci si : ℕ} (hci : ci < φ.length) (hsi : si < 3) :
    occVar φ ci si = (φ[ci][si]'(by rw [hWF.clause_length hci]; exact hsi)).1 := by
  unfold occVar
  rw [List.getD_eq_getElem _ _ hci,
    List.getD_eq_getElem _ _ (by rw [hWF.clause_length hci]; exact hsi)]

theorem occVar_mem_distinctVars {φ : CNF ℕ} (hWF : WellFormedPos3 φ)
    {ci si : ℕ} (hci : ci < φ.length) (hsi : si < 3) :
    occVar φ ci si ∈ φ.distinctVars := by
  rw [CNF.mem_distinctVars, occVar_eq_getElem hWF hci hsi]
  exact CNF.mem_vars.2 ⟨φ[ci], List.getElem_mem hci,
    (φ[ci][si]'(by rw [hWF.clause_length hci]; exact hsi)).2, List.getElem_mem _⟩

theorem mem_allOccs_iff {φ : CNF ℕ} {p : ℕ × ℕ} :
    p ∈ allOccs φ ↔ p.1 < φ.length ∧ p.2 < 3 := by
  simp only [allOccs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨ci, hci, si, hsi, heq⟩
    have : p = (ci, si) := heq.symm
    subst this
    rcases hsi with rfl | rfl | rfl <;> exact ⟨hci, by omega⟩
  · rintro ⟨hci, hsi⟩
    refine ⟨p.1, hci, p.2, by omega, rfl⟩

theorem allOccs_nodup (φ : CNF ℕ) : (allOccs φ).Nodup := by
  unfold allOccs
  refine List.nodup_flatMap.2 ⟨?_, ?_⟩
  · intro ci _
    exact (by decide : ([0, 1, 2] : List ℕ).Nodup).map fun a b h ↦ by simpa using h
  · refine List.nodup_range.imp_of_mem ?_
    intro ci1 ci2 _ _ hne p hp1 hp2
    simp only [List.mem_map] at hp1 hp2
    obtain ⟨s1, _, rfl⟩ := hp1
    obtain ⟨s2, _, h2⟩ := hp2
    exact hne (Prod.mk.inj h2).1.symm

theorem allOccs_length (φ : CNF ℕ) : (allOccs φ).length = 3 * φ.length := by
  unfold allOccs
  rw [List.length_flatMap]
  have : ((List.range φ.length).map fun ci ↦ ([0, 1, 2].map fun si ↦ (ci, si)).length) =
      List.replicate φ.length 3 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  rw [this, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

theorem mem_varOccs_iff {φ : CNF ℕ} {v : ℕ} {p : ℕ × ℕ} :
    p ∈ varOccs φ v ↔ p.1 < φ.length ∧ p.2 < 3 ∧ occVar φ p.1 p.2 = v := by
  change p ∈ (allOccs φ).filter (fun q ↦ decide (occVar φ q.1 q.2 = v)) ↔ _
  simp only [List.mem_filter, mem_allOccs_iff, decide_eq_true_eq, and_assoc]

theorem varOccs_nodup (φ : CNF ℕ) (v : ℕ) : (varOccs φ v).Nodup :=
  (allOccs_nodup φ).filter _

private def varBlock (φ : CNF ℕ) (v : ℕ) : List PearlDesc :=
  let occs := varOccs φ v
  occs.zipIdx.map fun q ↦ (q.1, (decide (0 < q.2), decide (q.2 + 1 < occs.length)))

private theorem varBlock_length (φ : CNF ℕ) (v : ℕ) :
    (varBlock φ v).length = (varOccs φ v).length := by
  simp [varBlock]

private theorem varBlock_map_fst (φ : CNF ℕ) (v : ℕ) :
    (varBlock φ v).map Prod.fst = varOccs φ v := by
  apply List.ext_getElem (by simp [varBlock])
  intro i hi _
  simp [varBlock]

private theorem varBlock_getElem (φ : CNF ℕ) (v : ℕ) {k : ℕ} (hk : k < (varBlock φ v).length) :
    (varBlock φ v)[k]'hk =
      ((varOccs φ v)[k]'(by simpa [varBlock_length] using hk),
        (decide (0 < k), decide (k + 1 < (varOccs φ v).length))) := by
  simp [varBlock]

theorem pearlList_map_fst_nodup (φ : CNF ℕ) : ((pearlList φ).map Prod.fst).Nodup := by
  change ((φ.distinctVars.flatMap (varBlock φ)).map Prod.fst).Nodup
  rw [List.map_flatMap]
  simp only [varBlock_map_fst]
  refine List.nodup_flatMap.2 ⟨fun v _ ↦ varOccs_nodup φ v, ?_⟩
  refine (CNF.nodup_distinctVars φ).imp_of_mem ?_
  intro v1 v2 _ _ hne p hp1 hp2
  rw [mem_varOccs_iff] at hp1 hp2
  exact hne (hp1.2.2.symm.trans hp2.2.2)

theorem mem_pearlList_map_fst_iff {φ : CNF ℕ} (hWF : WellFormedPos3 φ) {p : ℕ × ℕ} :
    p ∈ (pearlList φ).map Prod.fst ↔ p.1 < φ.length ∧ p.2 < 3 := by
  change p ∈ (φ.distinctVars.flatMap (varBlock φ)).map Prod.fst ↔ _
  rw [List.map_flatMap]
  simp only [varBlock_map_fst, List.mem_flatMap, mem_varOccs_iff]
  constructor
  · rintro ⟨_, _, h1, h2, _⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨occVar φ p.1 p.2, occVar_mem_distinctVars hWF h1 h2, h1, h2, rfl⟩

theorem pearlList_slot_lt {φ : CNF ℕ} {p : ℕ} (hp : p < (pearlList φ).length) :
    ((pearlList φ)[p]'hp).1.1 < φ.length ∧ ((pearlList φ)[p]'hp).1.2 < 3 := by
  have hmem : ((pearlList φ)[p]'hp).1 ∈ (φ.distinctVars.flatMap (varBlock φ)).map Prod.fst :=
    List.mem_map.2 ⟨(pearlList φ)[p]'hp, List.getElem_mem hp, rfl⟩
  rw [List.map_flatMap] at hmem
  simp only [varBlock_map_fst, List.mem_flatMap, mem_varOccs_iff] at hmem
  obtain ⟨_, _, h1, h2, _⟩ := hmem
  exact ⟨h1, h2⟩

theorem pearlList_length {φ : CNF ℕ} (hWF : WellFormedPos3 φ) :
    (pearlList φ).length = 3 * φ.length := by
  have h1 : ((pearlList φ).map Prod.fst).length = (allOccs φ).length := by
    rw [← List.toFinset_card_of_nodup (pearlList_map_fst_nodup φ),
        ← List.toFinset_card_of_nodup (allOccs_nodup φ)]
    congr 1
    ext p
    simp [mem_pearlList_map_fst_iff hWF, mem_allOccs_iff]
  simpa [allOccs_length] using h1

theorem pearlList_length_pos {φ : CNF ℕ} (hWF : WellFormedPos3 φ) : 0 < (pearlList φ).length := by
  rw [pearlList_length hWF]; have := hWF.length_pos; omega

theorem pearlList_fst_inj {φ : CNF ℕ} {p1 p2 : ℕ}
    (hp1 : p1 < (pearlList φ).length) (hp2 : p2 < (pearlList φ).length)
    (heq : ((pearlList φ)[p1]'hp1).1 = ((pearlList φ)[p2]'hp2).1) : p1 = p2 := by
  have hnd := pearlList_map_fst_nodup φ
  have hget : ((pearlList φ).map Prod.fst)[p1]'(by simpa using hp1) =
      ((pearlList φ).map Prod.fst)[p2]'(by simpa using hp2) := by
    simpa using heq
  exact (List.Nodup.getElem_inj_iff hnd).1 hget

theorem pearlList_occ_bijection {φ : CNF ℕ} (hWF : WellFormedPos3 φ)
    {ci si : ℕ} (hci : ci < φ.length) (hsi : si < 3) :
    ∃! p : ℕ, ∃ hp : p < (pearlList φ).length, ((pearlList φ)[p]'hp).1 = (ci, si) := by
  have hmem : (ci, si) ∈ (pearlList φ).map Prod.fst :=
    (mem_pearlList_map_fst_iff hWF).2 ⟨hci, hsi⟩
  obtain ⟨p, hp, hget⟩ := List.getElem_of_mem hmem
  have hp' : p < (pearlList φ).length := by simpa using hp
  refine ⟨p, ⟨hp', by simpa using hget⟩, ?_⟩
  rintro p' ⟨hp'', hget'⟩
  exact pearlList_fst_inj hp'' hp' (hget'.trans (by simpa using hget.symm))

theorem pearlList_hasPrev_zero {φ : CNF ℕ} (h0 : 0 < (pearlList φ).length) :
    ((pearlList φ)[0]'h0).2.1 = false := by
  have h0' : 0 < (φ.distinctVars.flatMap (varBlock φ)).length := h0
  obtain ⟨i, hi, k, hk, heq⟩ := flatMap_index_decomp φ.distinctVars (varBlock φ) h0'
  have hk0 : k = 0 := by omega
  obtain ⟨hlt, hget⟩ := flatMap_getElem_offset φ.distinctVars (varBlock φ) hi hk
  have hget0 : (pearlList φ)[0]'h0 = (varBlock φ φ.distinctVars[i])[k]'hk := by
    change (φ.distinctVars.flatMap (varBlock φ))[0]'h0' = _
    simpa [← heq] using hget
  rw [hget0, varBlock_getElem]
  simp [hk0]

theorem pearlList_hasNext_last {φ : CNF ℕ} (hpos : 0 < (pearlList φ).length) :
    ((pearlList φ)[(pearlList φ).length - 1]'(by omega)).2.2 = false := by
  have hlt_last : (pearlList φ).length - 1 < (φ.distinctVars.flatMap (varBlock φ)).length := by
    change (pearlList φ).length - 1 < (pearlList φ).length; omega
  obtain ⟨i, hi, k, hk, heq⟩ := flatMap_index_decomp φ.distinctVars (varBlock φ) hlt_last
  obtain ⟨_, hget⟩ := flatMap_getElem_offset φ.distinctVars (varBlock φ) hi hk
  have hgetL : (pearlList φ)[(pearlList φ).length - 1]'(by omega) =
      (varBlock φ φ.distinctVars[i])[k]'hk := by
    change (φ.distinctVars.flatMap (varBlock φ))[(pearlList φ).length - 1]'hlt_last = _
    simpa [← heq] using hget
  rw [hgetL, varBlock_getElem]
  have hnotlt : ¬(k + 1 < (varOccs φ φ.distinctVars[i]).length) := by
    intro hk1
    have hk1' : k + 1 < (varBlock φ φ.distinctVars[i]).length := by
      simpa [varBlock_length] using hk1
    obtain ⟨hlt2, _⟩ := flatMap_getElem_offset φ.distinctVars (varBlock φ) hi hk1'
    change flatMapOffset φ.distinctVars (varBlock φ) i + (k + 1) < (pearlList φ).length at hlt2
    omega
  simp [hnotlt]

theorem pearlList_step_properties {φ : CNF ℕ} {p : ℕ} (hp : p + 1 < (pearlList φ).length) :
    ((pearlList φ)[p + 1]'hp).2.1 = ((pearlList φ)[p]'(by omega)).2.2 ∧
    (((pearlList φ)[p]'(by omega)).2.2 = true →
      occVar φ ((pearlList φ)[p]'(by omega)).1.1 ((pearlList φ)[p]'(by omega)).1.2 =
      occVar φ ((pearlList φ)[p + 1]'hp).1.1 ((pearlList φ)[p + 1]'hp).1.2) := by
  have hp0 : p < (φ.distinctVars.flatMap (varBlock φ)).length := by
    change p < (pearlList φ).length; omega
  have hp1 : p + 1 < (φ.distinctVars.flatMap (varBlock φ)).length := hp
  obtain ⟨i, hi, k, hk, heq⟩ := flatMap_index_decomp φ.distinctVars (varBlock φ) hp0
  obtain ⟨_, hget⟩ := flatMap_getElem_offset φ.distinctVars (varBlock φ) hi hk
  have hgetP : (pearlList φ)[p]'(by omega) = (varBlock φ φ.distinctVars[i])[k]'hk := by
    change (φ.distinctVars.flatMap (varBlock φ))[p]'hp0 = _
    simpa [← heq] using hget
  by_cases hk1 : k + 1 < (varBlock φ φ.distinctVars[i]).length
  · obtain ⟨_, hget1⟩ := flatMap_getElem_offset φ.distinctVars (varBlock φ) hi hk1
    have heq1 : p + 1 = flatMapOffset φ.distinctVars (varBlock φ) i + (k + 1) := by omega
    have hgetP1 : (pearlList φ)[p + 1]'hp = (varBlock φ φ.distinctVars[i])[k + 1]'hk1 := by
      change (φ.distinctVars.flatMap (varBlock φ))[p + 1]'hp1 = _
      simpa [← heq1] using hget1
    rw [hgetP, hgetP1, varBlock_getElem, varBlock_getElem]
    have hk1_occ : k + 1 < (varOccs φ φ.distinctVars[i]).length := by
      simpa [varBlock_length] using hk1
    have hmem0 : (varOccs φ φ.distinctVars[i])[k]'(by simpa [varBlock_length] using hk) ∈
        varOccs φ φ.distinctVars[i] := List.getElem_mem _
    have hmem1 : (varOccs φ φ.distinctVars[i])[k + 1]'hk1_occ ∈
        varOccs φ φ.distinctVars[i] := List.getElem_mem _
    refine ⟨by simp [hk1_occ], fun _ ↦ ?_⟩
    exact ((mem_varOccs_iff.1 hmem0).2.2).trans ((mem_varOccs_iff.1 hmem1).2.2).symm
  · obtain ⟨i2, hi2, k2, hk2, heq2⟩ := flatMap_index_decomp φ.distinctVars (varBlock φ) hp1
    obtain ⟨_, hget2⟩ := flatMap_getElem_offset φ.distinctVars (varBlock φ) hi2 hk2
    have hgetP1 : (pearlList φ)[p + 1]'hp = (varBlock φ φ.distinctVars[i2])[k2]'hk2 := by
      change (φ.distinctVars.flatMap (varBlock φ))[p + 1]'hp1 = _
      simpa [← heq2] using hget2
    have hi_lt : i < i2 := by
      by_contra hge
      have hle : i2 ≤ i := by omega
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · omega
      · have h1 := flatMapOffset_succ φ.distinctVars (varBlock φ) hi2
        have h2 := flatMapOffset_mono φ.distinctVars (varBlock φ) (show i2 + 1 ≤ i by omega)
        omega
    have hk2_zero : k2 = 0 := by
      have h1 := flatMapOffset_succ φ.distinctVars (varBlock φ) hi
      have h2 := flatMapOffset_mono φ.distinctVars (varBlock φ) (show i + 1 ≤ i2 by omega)
      omega
    rw [hgetP, hgetP1, varBlock_getElem, varBlock_getElem]
    have hk_notlt : ¬(k + 1 < (varOccs φ φ.distinctVars[i]).length) := by
      rw [← varBlock_length]; omega
    simp [hk_notlt, hk2_zero]

theorem pearlList_sameVar_chain {φ : CNF ℕ} {p1 p2 : ℕ}
    (hp1 : p1 < (pearlList φ).length) (hp2 : p2 < (pearlList φ).length)
    (hsame : occVar φ ((pearlList φ)[p1]'hp1).1.1 ((pearlList φ)[p1]'hp1).1.2 =
             occVar φ ((pearlList φ)[p2]'hp2).1.1 ((pearlList φ)[p2]'hp2).1.2) :
    ∀ p, p1 ≤ p → ∀ (h2 : p < p2), ((pearlList φ)[p]'(by omega)).2.2 = true := by
  have hp1' : p1 < (φ.distinctVars.flatMap (varBlock φ)).length := hp1
  have hp2' : p2 < (φ.distinctVars.flatMap (varBlock φ)).length := hp2
  obtain ⟨i1, hi1, k1, hk1, heq1⟩ := flatMap_index_decomp φ.distinctVars (varBlock φ) hp1'
  obtain ⟨i2, hi2, k2, hk2, heq2⟩ := flatMap_index_decomp φ.distinctVars (varBlock φ) hp2'
  obtain ⟨_, hget1⟩ := flatMap_getElem_offset φ.distinctVars (varBlock φ) hi1 hk1
  obtain ⟨_, hget2⟩ := flatMap_getElem_offset φ.distinctVars (varBlock φ) hi2 hk2
  have hg1 : (pearlList φ)[p1]'hp1 = (varBlock φ φ.distinctVars[i1])[k1]'hk1 := by
    change (φ.distinctVars.flatMap (varBlock φ))[p1]'hp1' = _
    simpa [← heq1] using hget1
  have hg2 : (pearlList φ)[p2]'hp2 = (varBlock φ φ.distinctVars[i2])[k2]'hk2 := by
    change (φ.distinctVars.flatMap (varBlock φ))[p2]'hp2' = _
    simpa [← heq2] using hget2
  have hv1 : occVar φ ((pearlList φ)[p1]'hp1).1.1 ((pearlList φ)[p1]'hp1).1.2 =
      φ.distinctVars[i1] := by
    rw [hg1, varBlock_getElem]
    exact (mem_varOccs_iff.1 (List.getElem_mem (by simpa [varBlock_length] using hk1))).2.2
  have hv2 : occVar φ ((pearlList φ)[p2]'hp2).1.1 ((pearlList φ)[p2]'hp2).1.2 =
      φ.distinctVars[i2] := by
    rw [hg2, varBlock_getElem]
    exact (mem_varOccs_iff.1 (List.getElem_mem (by simpa [varBlock_length] using hk2))).2.2
  have hi_eq : i1 = i2 :=
    (List.Nodup.getElem_inj_iff (CNF.nodup_distinctVars φ)).1 (hv1.symm.trans (hsame.trans hv2))
  subst hi_eq
  intro p hle1 hlt2
  let k := p - flatMapOffset φ.distinctVars (varBlock φ) i1
  have hk_lt : k < (varBlock φ φ.distinctVars[i1]).length := by omega
  have hk_succ_lt : k + 1 < (varOccs φ φ.distinctVars[i1]).length := by
    rw [← varBlock_length]; omega
  obtain ⟨_, hgetp⟩ := flatMap_getElem_offset φ.distinctVars (varBlock φ) hi1 hk_lt
  have hgp : (pearlList φ)[p]'(by omega) = (varBlock φ φ.distinctVars[i1])[k]'hk_lt := by
    have hp_eq : flatMapOffset φ.distinctVars (varBlock φ) i1 + k = p := by omega
    change (φ.distinctVars.flatMap (varBlock φ))[p]'(by change p < (pearlList φ).length; omega) = _
    simpa [hp_eq] using hgetp
  rw [hgp, varBlock_getElem]
  simp [hk_succ_lt]

end Papers.arxiv_2206_08631
