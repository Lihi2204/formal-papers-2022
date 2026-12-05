module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaella Mulas, Jiaxi Nie, "On Tur\'an
   numbers for disconnected hypergraphs", arXiv:2207.10052, https://arxiv.org/abs/2207.10052,
   DOI: https://doi.org/10.1007/s10474-023-01340-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10052.IndepSequence
public import Mathlib.Topology.Order.LiminfLimsup

import PaperLib.Combinatorics.Hypergraph.DeCaen
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic Dual Turán Sequence Densities: Blow-Up Limit and Decomposition

This module formalizes the singleton blow-up limit, de Caen positivity, and the decomposition
theorem from Section 2 of Raffaella Mulas and Jiaxi Nie,
*On Turán numbers for disconnected hypergraphs* (`arXiv:2207.10052v2`,
`Turan.tex`), inside `namespace Papers.arxiv_2207_10052`.

## Main declarations

- **Singleton blow-up limit and positivity**: `Papers.arxiv_2207_10052.modClass`, `modBlowup`,
  `modBlowup_def`, `mem_modBlowup_edges_iff`, `tendsto_dualTuranSeq_singleton_div_choose`,
  `one_div_choose_le_dualTuranSeqDensity_singleton`, `dualTuranSeqDensity_singleton_pos`.
- **Decomposition theorem**:
  `Papers.arxiv_2207_10052.tendsto_dualTuranSeq_sum_singleton_div_choose`,
  `dualTuranSeqDensity_sum_singleton`, `tendsto_dualTuranSeq_div_choose_of_sub_one_le`,
  `dualTuranSeqDensity_eq_sum_rpow`.

## Source correspondence

All labels and line numbers below refer to `Turan.tex`
(`arXiv:2207.10052v2`):

- Section 2 (, lines 165–170):
  `tendsto_dualTuranSeq_singleton_div_choose`, `one_div_choose_le_dualTuranSeqDensity_singleton`,
  `dualTuranSeqDensity_singleton_pos`.
-  (lines 232–258): `tendsto_dualTuranSeq_sum_singleton_div_choose`,
  `dualTuranSeqDensity_sum_singleton`, `tendsto_dualTuranSeq_div_choose_of_sub_one_le`,
  `dualTuranSeqDensity_eq_sum_rpow`.

## Formalization Notes

None.
-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2207_10052

/-! ### Singleton Blow-Up Limit and Positivity -/

section SingletonLimit

/-- Residue class `v ↦ ⟨v % N, _⟩` from `Fin n` to `Fin N` for `0 < N`. -/
def modClass (N n : ℕ) (hN : 0 < N) (v : Fin n) : Fin N :=
  ⟨v.1 % N, Nat.mod_lt v.1 hN⟩

private def modRep (N n : ℕ) (hNn : N ≤ n) (j : Fin N) : Fin n :=
  ⟨j.1, lt_of_lt_of_le j.2 hNn⟩

private lemma modClass_modRep {N n : ℕ} (hN : 0 < N) (hNn : N ≤ n) (j : Fin N) :
    modClass N n hN (modRep N n hNn j) = j :=
  Fin.ext (Nat.mod_eq_of_lt j.2)

private lemma modRep_injective {N n : ℕ} (hNn : N ≤ n) :
    Function.Injective (modRep N n hNn) := fun _ _ h ↦ by
  simpa [modRep, Fin.ext_iff] using h

/-- The **balanced `Mod N` blow-up** of `H : UniformHypergraph r (Fin N)` on `Fin n` (`0 < N`):
an `r`-subset `e ⊆ Fin n` is an edge iff either `e` repeats a residue class modulo `N` or its
residue-class image `e.image (modClass N n hN)` is an edge of `H`. -/
def modBlowup {r N : ℕ} (hN : 0 < N) (H : UniformHypergraph r (Fin N)) (n : ℕ) :
    UniformHypergraph r (Fin n) where
  edges := (Finset.univ : Finset (Fin n)).powersetCard r |>.filter fun e ↦
    ¬ Set.InjOn (modClass N n hN) e ∨ e.image (modClass N n hN) ∈ H.edges
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `Papers.arxiv_2207_10052.modBlowup`. -/
lemma modBlowup_def {r N : ℕ} (hN : 0 < N) (H : UniformHypergraph r (Fin N)) (n : ℕ) :
    modBlowup hN H n =
      ⟨(Finset.univ : Finset (Fin n)).powersetCard r |>.filter fun e ↦
        ¬ Set.InjOn (modClass N n hN) e ∨ e.image (modClass N n hN) ∈ H.edges,
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for `(modBlowup hN H n).edges`. -/
@[simp, grind =]
theorem mem_modBlowup_edges_iff {r N : ℕ} (hN : 0 < N) (H : UniformHypergraph r (Fin N))
    {n : ℕ} {e : Finset (Fin n)} :
    e ∈ (modBlowup hN H n).edges ↔
      #e = r ∧ (¬ Set.InjOn (modClass N n hN) e ∨ e.image (modClass N n hN) ∈ H.edges) := by
  rw [modBlowup_def]
  simp [mem_powersetCard]

private lemma modBlowup_isConnected {r N : ℕ} (hr : 2 ≤ r) (hrN : r ≤ N) (hN : 0 < N)
    {H : UniformHypergraph r (Fin N)} (hconn : IsConnected H) {n : ℕ} (hNn : N ≤ n) :
    IsConnected (modBlowup hN H n) := by
  rw [isConnected_def, Hypergraph.isConnected_def]
  have h0 : (⟨0, by omega⟩ : Fin n) ∈ (modBlowup hN H n).toHypergraph.vertexSet := by
    rw [toHypergraph_vertexSet]; exact Set.mem_univ _
  refine ⟨⟨⟨0, by omega⟩, h0⟩, fun u _ v _ ↦ ?_⟩
  have hrep_reach : ∀ {j₁ j₂ : Fin N},
      Relation.ReflTransGen H.toHypergraph.Adj j₁ j₂ →
        Relation.ReflTransGen (modBlowup hN H n).toHypergraph.Adj
          (modRep N n hNn j₁) (modRep N n hNn j₂) := by
    intro j₁ j₂ hrel
    induction hrel with
    | refl => exact .refl
    | @tail a b _ hadj ih =>
      refine ih.tail ?_
      rcases hadj with ⟨e, he, hae, hbe⟩
      rw [toHypergraph_edgeSet] at he
      rcases he with ⟨e₀, he₀, rfl⟩
      let e' : Finset (Fin n) := e₀.image (modRep N n hNn)
      have he'_card : #e' = r := by
        rw [card_image_of_injective _ (modRep_injective hNn), H.edge_card e₀ he₀]
      have he'_img : e'.image (modClass N n hN) = e₀ := by
        ext j
        simp only [e', mem_image]
        refine ⟨fun ⟨w, ⟨k, hk, hkw⟩, hkj⟩ ↦ ?_, fun hj ↦ ⟨modRep N n hNn j, ⟨j, hj, rfl⟩,
          modClass_modRep hN hNn j⟩⟩
        rw [← hkj, ← hkw, modClass_modRep hN hNn k]
        exact hk
      have he'_edge : e' ∈ (modBlowup hN H n).edges :=
        (mem_modBlowup_edges_iff hN H).mpr ⟨he'_card, Or.inr (he'_img ▸ he₀)⟩
      exact ⟨(e' : Set (Fin n)), coe_mem_toHypergraph_edgeSet.mpr he'_edge,
        Finset.mem_coe.mpr (mem_image_of_mem _ (Finset.mem_coe.mp hae)),
        Finset.mem_coe.mpr (mem_image_of_mem _ (Finset.mem_coe.mp hbe))⟩
  have hto_rep : ∀ w : Fin n,
      (modBlowup hN H n).toHypergraph.VertReachable w (modRep N n hNn (modClass N n hN w)) := by
    intro w
    let r0 := modRep N n hNn (modClass N n hN w)
    by_cases hwr : w = r0
    · change (modBlowup hN H n).toHypergraph.VertReachable w r0
      rw [← hwr]
      exact Hypergraph.VertReachable.refl (by rw [toHypergraph_vertexSet]; exact Set.mem_univ _)
    · have hsub : r - 2 ≤ #(Finset.univ \ ({w, r0} : Finset (Fin n))) := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hwr]
        omega
      obtain ⟨e₀, he₀_sub, he₀_card⟩ := Finset.exists_subset_card_eq hsub
      have hw_not : w ∉ e₀ := fun hw ↦ (mem_sdiff.mp (he₀_sub hw)).2 (by simp)
      have hr0_not : r0 ∉ e₀ := fun hr0 ↦ (mem_sdiff.mp (he₀_sub hr0)).2 (by simp)
      let e : Finset (Fin n) := insert w (insert r0 e₀)
      have he_card : #e = r := by
        rw [card_insert_of_notMem (by simp [hwr, hw_not]), card_insert_of_notMem hr0_not, he₀_card]
        omega
      have hnot_inj : ¬ Set.InjOn (modClass N n hN) e := by
        intro hinj
        have hw_mem : w ∈ (e : Set (Fin n)) := Finset.mem_coe.mpr (mem_insert_self w _)
        have hr0_mem : r0 ∈ (e : Set (Fin n)) :=
          Finset.mem_coe.mpr (mem_insert_of_mem (mem_insert_self r0 e₀))
        have hcls : modClass N n hN w = modClass N n hN r0 :=
          (modClass_modRep hN hNn (modClass N n hN w)).symm
        exact hwr (hinj hw_mem hr0_mem hcls)
      have he_edge : e ∈ (modBlowup hN H n).edges :=
        (mem_modBlowup_edges_iff hN H).mpr ⟨he_card, Or.inl hnot_inj⟩
      exact Hypergraph.VertReachable.of_mem_edgeSet
        (coe_mem_toHypergraph_edgeSet.mpr he_edge)
        (Finset.mem_coe.mpr (mem_insert_self w _))
        (Finset.mem_coe.mpr (mem_insert_of_mem (mem_insert_self r0 e₀)))
  rw [isConnected_def, Hypergraph.isConnected_def] at hconn
  have hmid_vert : H.toHypergraph.VertReachable (modClass N n hN u) (modClass N n hN v) :=
    hconn.2 (by simp) (by simp)
  have hmid : (modBlowup hN H n).toHypergraph.VertReachable
      (modRep N n hNn (modClass N n hN u)) (modRep N n hNn (modClass N n hN v)) :=
    ⟨by simp, by simp, hrep_reach hmid_vert.2.2⟩
  exact (hto_rep u).trans (hmid.trans (hto_rep v).symm)

private lemma modBlowup_indepNum_eq {r N s : ℕ} (hr : 2 ≤ r) (hN : 0 < N) (hs : r - 1 ≤ s)
    {H : UniformHypergraph r (Fin N)} (hind : H.indepNum = s) {n : ℕ} (hNn : N ≤ n) :
    (modBlowup hN H n).indepNum = s := by
  refine le_antisymm ?_ ?_
  · rw [indepNum_def]
    refine Finset.sup_le fun I hI ↦ ?_
    have hIind : (modBlowup hN H n).IsStrongIndep I := (mem_filter.mp hI).2
    by_cases hIr : #I < r
    · omega
    · have hIr_le : r ≤ #I := by omega
      have hinj : Set.InjOn (modClass N n hN) I := by
        intro u hu v hv hcls
        by_contra huv
        have hsub : r - 2 ≤ #(I \ ({u, v} : Finset (Fin n))) := by
          rw [card_sdiff_of_subset (insert_subset hu (singleton_subset_iff.mpr hv)),
            card_pair huv]
          omega
        obtain ⟨e₀, he₀_sub, he₀_card⟩ := Finset.exists_subset_card_eq hsub
        have hu_not : u ∉ e₀ := fun h ↦ (mem_sdiff.mp (he₀_sub h)).2 (by simp)
        have hv_not : v ∉ e₀ := fun h ↦ (mem_sdiff.mp (he₀_sub h)).2 (by simp)
        let e : Finset (Fin n) := insert u (insert v e₀)
        have he_card : #e = r := by
          rw [card_insert_of_notMem (by simp [huv, hu_not]), card_insert_of_notMem hv_not, he₀_card]
          omega
        have hnot_inj : ¬ Set.InjOn (modClass N n hN) e := fun hinj_e ↦
          huv (hinj_e (Finset.mem_coe.mpr (by simp [e])) (Finset.mem_coe.mpr (by simp [e])) hcls)
        have he_edge : e ∈ (modBlowup hN H n).edges :=
          (mem_modBlowup_edges_iff hN H).mpr ⟨he_card, Or.inl hnot_inj⟩
        have he_subI : e ⊆ I := insert_subset hu (insert_subset hv (he₀_sub.trans sdiff_subset))
        exact isStrongIndep_iff.mp hIind e he_edge he_subI
      have hJind : H.IsStrongIndep (I.image (modClass N n hN)) := by
        rw [isStrongIndep_iff]
        intro f hf hfI
        have hfcard : #f = r := H.edge_card f hf
        have hex : ∀ j ∈ f, ∃ v ∈ I, modClass N n hN v = j := fun j hj ↦
          mem_image.mp (hfI hj)
        let e : Finset (Fin n) := f.attach.image fun j ↦ (hex j.1 j.2).choose
        have he_subI : e ⊆ I := by
          intro v hv
          rcases mem_image.mp hv with ⟨j, _, rfl⟩
          exact (hex j.1 j.2).choose_spec.1
        have he_img : e.image (modClass N n hN) = f := by
          ext k
          simp only [e, mem_image, mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
            rwa [(hex j hj).choose_spec.2]
          · intro hk
            exact ⟨(hex k hk).choose, ⟨k, hk, rfl⟩, (hex k hk).choose_spec.2⟩
        have he_card : #e = r := by
          have hinj_e : Set.InjOn (modClass N n hN) e := hinj.mono he_subI
          rw [← card_image_of_injOn hinj_e, he_img, hfcard]
        have he_edge : e ∈ (modBlowup hN H n).edges :=
          (mem_modBlowup_edges_iff hN H).mpr ⟨he_card, Or.inr (he_img ▸ hf)⟩
        exact isStrongIndep_iff.mp hIind e he_edge he_subI
      have hcard_eq : #I = #(I.image (modClass N n hN)) := (card_image_of_injOn hinj).symm
      rw [hcard_eq]
      exact hind ▸ H.card_le_indepNum_of_isStrongIndep hJind
  · obtain ⟨J, hJind, hJcard⟩ := H.exists_isStrongIndep_card_eq_indepNum (by omega)
    let I : Finset (Fin n) := J.image (modRep N n hNn)
    have hIcard : #I = s := by
      rw [card_image_of_injective _ (modRep_injective hNn), hJcard, hind]
    have hIind : (modBlowup hN H n).IsStrongIndep I := by
      rw [isStrongIndep_iff]
      intro e he heI
      rcases (mem_modBlowup_edges_iff hN H).mp he with ⟨_, hnot_inj | himg⟩
      · refine hnot_inj fun u hu v hv hcls ↦ ?_
        rcases mem_image.mp (heI hu) with ⟨j₁, _, rfl⟩
        rcases mem_image.mp (heI hv) with ⟨j₂, _, rfl⟩
        rw [modClass_modRep, modClass_modRep] at hcls
        rw [hcls]
      · refine isStrongIndep_iff.mp hJind _ himg fun j hj ↦ ?_
        rcases mem_image.mp hj with ⟨v, hv, rfl⟩
        rcases mem_image.mp (heI hv) with ⟨k, hkJ, rfl⟩
        rwa [modClass_modRep]
    exact hIcard ▸ (modBlowup hN H n).card_le_indepNum_of_isStrongIndep hIind

private lemma card_filter_modClass_le (N n : ℕ) (hN : 0 < N) (j : Fin N) :
    #((Finset.univ : Finset (Fin n)).filter fun v ↦ modClass N n hN v = j) ≤ n / N + 1 := by
  let F := (Finset.univ : Finset (Fin n)).filter fun v ↦ modClass N n hN v = j
  let g : Fin n → Fin (n / N + 1) := fun v ↦
    ⟨v.1 / N, Nat.lt_succ_of_le (Nat.div_le_div_right v.2.le)⟩
  have hinj : Set.InjOn g F := by
    intro u hu v hv hEq
    have hmod : u.1 % N = v.1 % N := by
      have hu' := congrArg Fin.val (mem_filter.mp hu).2
      have hv' := congrArg Fin.val (mem_filter.mp hv).2
      exact hu'.trans hv'.symm
    have hdiv : u.1 / N = v.1 / N := congrArg Fin.val hEq
    exact Fin.ext (by rw [← Nat.div_add_mod u.1 N, ← Nat.div_add_mod v.1 N, hdiv, hmod])
  calc #F = #(F.image g) := (card_image_of_injOn hinj).symm
    _ ≤ #(Finset.univ : Finset (Fin (n / N + 1))) := card_le_card (subset_univ _)
    _ = n / N + 1 := by simp

private lemma card_edges_modBlowup_le {r N : ℕ} (_hr : 2 ≤ r) (hN : 0 < N)
    (H : UniformHypergraph r (Fin N)) (n : ℕ) :
    #(modBlowup hN H n).edges ≤
      #H.edges * (n / N + 1) ^ r + N * (n / N + 1).choose 2 * n.choose (r - 2) := by
  classical
  let E₁ : Finset (Finset (Fin n)) := (modBlowup hN H n).edges.filter fun e : Finset (Fin n) ↦
    Set.InjOn (modClass N n hN) (e : Set (Fin n)) ∧ e.image (modClass N n hN) ∈ H.edges
  let E₂ : Finset (Finset (Fin n)) := (modBlowup hN H n).edges.filter fun e : Finset (Fin n) ↦
    ¬ Set.InjOn (modClass N n hN) (e : Set (Fin n))
  have hsub : (modBlowup hN H n).edges ⊆ E₁ ∪ E₂ := by
    intro e he
    rcases (mem_modBlowup_edges_iff hN H).mp he with ⟨_, hnot | himg⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨he, hnot⟩)
    · by_cases hinj : Set.InjOn (modClass N n hN) (e : Set (Fin n))
      · exact mem_union_left _ (mem_filter.mpr ⟨he, hinj, himg⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he, hinj⟩)
  let F : Fin N → Finset (Fin n) := fun j ↦
    (Finset.univ : Finset (Fin n)).filter fun v ↦ modClass N n hN v = j
  have hE₁ : #E₁ ≤ #H.edges * (n / N + 1) ^ r := by
    rw [card_eq_sum_card_fiberwise (s := E₁) (f := fun e ↦ e.image (modClass N n hN))
      (t := H.edges) (fun e he ↦ (mem_filter.mp he).2.2)]
    calc ∑ f ∈ H.edges, #{e ∈ E₁ | e.image (modClass N n hN) = f}
        ≤ ∑ _f ∈ H.edges, (n / N + 1) ^ r := by
          refine sum_le_sum fun f hf ↦ ?_
          let S := E₁.filter fun e ↦ e.image (modClass N n hN) = f
          let G := (Finset.univ : Finset ((j : ↥f) → ↥(F j.1)))
          have hS_sub : S ⊆ G.image fun g ↦ (Finset.univ : Finset ↥f).image fun j ↦ (g j).1 := by
            intro e he
            have heE₁ := (mem_filter.mp he).1
            have himg := (mem_filter.mp he).2
            have hinj := (mem_filter.mp heE₁).2.1
            have hex : ∀ j : ↥f, ∃ v ∈ e, modClass N n hN v = j.1 := fun j ↦
              mem_image.mp (himg.symm ▸ j.2)
            let g : (j : ↥f) → ↥(F j.1) := fun j ↦
              ⟨(hex j).choose, mem_filter.mpr ⟨mem_univ _, (hex j).choose_spec.2⟩⟩
            refine mem_image.mpr ⟨g, mem_univ g, ?_⟩
            ext v
            simp only [mem_image, mem_univ, true_and, g]
            constructor
            · rintro ⟨j, rfl⟩
              exact (hex j).choose_spec.1
            · intro hv
              let j : ↥f := ⟨modClass N n hN v, himg ▸ mem_image_of_mem _ hv⟩
              refine ⟨j, hinj (hex j).choose_spec.1 hv (hex j).choose_spec.2⟩
          calc #S ≤ #(G.image fun g ↦ (Finset.univ : Finset ↥f).image fun j ↦ (g j).1) :=
                card_le_card hS_sub
            _ ≤ #G := card_image_le
            _ = ∏ j : ↥f, #(F j.1) := by
                rw [card_univ, Fintype.card_pi]
                simp [Fintype.card_coe]
            _ ≤ ∏ _j : ↥f, (n / N + 1) :=
                Finset.prod_le_prod fun j _ ↦ card_filter_modClass_le N n hN j.1
            _ = (n / N + 1) ^ r := by
                rw [prod_const, card_univ, Fintype.card_coe, H.edge_card f hf]
      _ = #H.edges * (n / N + 1) ^ r := by rw [sum_const, smul_eq_mul]
  have hE₂ : #E₂ ≤ N * (n / N + 1).choose 2 * n.choose (r - 2) := by
    let P := (Finset.univ : Finset (Fin N)).biUnion fun j ↦ (F j).powersetCard 2
    let Q := (Finset.univ : Finset (Fin n)).powersetCard (r - 2)
    have hE₂_sub : E₂ ⊆ (P ×ˢ Q).image fun pq ↦ pq.1 ∪ pq.2 := by
      intro e he
      have heE := (mem_filter.mp he).1
      have hnot_inj := (mem_filter.mp he).2
      have hecard : #e = r := (modBlowup hN H n).edge_card e heE
      have hex_pair : ∃ u ∈ (e : Set (Fin n)), ∃ v ∈ (e : Set (Fin n)),
          modClass N n hN u = modClass N n hN v ∧ u ≠ v := by
        by_contra hno
        push Not at hno
        exact hnot_inj fun u hu v hv hcls ↦ hno u hu v hv hcls
      rcases hex_pair with ⟨u, hu, v, hv, hcls, huv⟩
      let j := modClass N n hN u
      have hp_sub : ({u, v} : Finset (Fin n)) ⊆ e :=
        insert_subset (Finset.mem_coe.mp hu) (singleton_subset_iff.mpr (Finset.mem_coe.mp hv))
      have hp_mem : ({u, v} : Finset (Fin n)) ∈ P := by
        refine mem_biUnion.mpr ⟨j, mem_univ j, mem_powersetCard.mpr ⟨?_, card_pair huv⟩⟩
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
        · rw [mem_singleton.mp hx']
          exact mem_filter.mpr ⟨mem_univ _, hcls.symm⟩
      have hq_mem : e \ {u, v} ∈ Q := mem_powersetCard.mpr
        ⟨subset_univ _, by rw [card_sdiff_of_subset hp_sub, hecard, card_pair huv]⟩
      refine mem_image.mpr ⟨({u, v}, e \ {u, v}), mem_product.mpr ⟨hp_mem, hq_mem⟩, ?_⟩
      exact union_sdiff_of_subset hp_sub
    have hP_card : #P ≤ N * (n / N + 1).choose 2 := by
      calc #P ≤ ∑ j : Fin N, #((F j).powersetCard 2) := card_biUnion_le
        _ = ∑ j : Fin N, (#(F j)).choose 2 :=
            sum_congr rfl fun j _ ↦ card_powersetCard 2 (F j)
        _ ≤ ∑ _j : Fin N, (n / N + 1).choose 2 :=
            sum_le_sum fun j _ ↦ Nat.choose_mono 2 (card_filter_modClass_le N n hN j)
        _ = N * (n / N + 1).choose 2 := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    calc #E₂ ≤ #((P ×ˢ Q).image fun pq ↦ pq.1 ∪ pq.2) := card_le_card hE₂_sub
      _ ≤ #(P ×ˢ Q) := card_image_le
      _ = #P * #Q := card_product P Q
      _ ≤ N * (n / N + 1).choose 2 * n.choose (r - 2) := by
          rw [card_powersetCard, card_univ, Fintype.card_fin]
          exact Nat.mul_le_mul_right _ hP_card
  exact (card_le_card hsub).trans ((card_union_le E₁ E₂).trans (Nat.add_le_add hE₁ hE₂))

private lemma dualTuranSeq_singleton_le_modBlowup {r s N n : ℕ} (hr : 2 ≤ r) (hrN : r ≤ N)
    (hs : r - 1 ≤ s) (hsn : s + 1 ≤ N) (hNn : N ≤ n) :
    (dualTuranSeq r {s} n : ℝ) ≤
      (dualTuranSeq r {s} N : ℝ) * ((n / N + 1 : ℕ) : ℝ) ^ r +
        (N : ℝ) * (((n / N + 1).choose 2 : ℕ) : ℝ) * (n.choose (r - 2) : ℝ) := by
  have hNpos : 0 < N := by omega
  have hmax : max r (s + 1) ≤ N := max_le hrN hsn
  obtain ⟨H, hHseq, hHcard⟩ := exists_card_edges_eq_dualTuranSeq (S := {s})
    (exists_indepSeq_eq_singleton hr hs hmax)
  rcases (indepSeq_eq_singleton_iff (by omega)).mp hHseq with ⟨hHconn, hHind⟩
  let G := modBlowup hNpos H n
  have hGconn : IsConnected G := modBlowup_isConnected hr hrN hNpos hHconn hNn
  have hGind : G.indepNum = s := modBlowup_indepNum_eq hr hNpos hs hHind hNn
  have hGseq : indepSeq G = {s} := (indepSeq_eq_singleton_iff (by omega)).mpr ⟨hGconn, hGind⟩
  have hle : dualTuranSeq r {s} n ≤ #G.edges := by
    simpa [Fintype.card_fin] using dualTuranSeq_le_card_edges hGseq
  have hbound : #G.edges ≤
      dualTuranSeq r {s} N * (n / N + 1) ^ r + N * (n / N + 1).choose 2 * n.choose (r - 2) := by
    rw [← hHcard]
    exact card_edges_modBlowup_le hr hNpos H n
  exact_mod_cast hle.trans hbound

private lemma tendsto_div_add_one_div (N : ℕ) (hN : 0 < N) :
    Tendsto (fun n : ℕ ↦ ((n / N + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1 / (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo : ∀ᶠ n : ℕ in atTop,
      (1 / (N : ℝ) - 1 / (n : ℝ)) ≤ ((n / N + 1 : ℕ) : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmod := Nat.mod_lt n hN
    have hdiv := Nat.div_add_mod n N
    have hnat : n ≤ (n / N + 1) * N := by nlinarith
    have hreal : (n : ℝ) ≤ ((n / N + 1 : ℕ) : ℝ) * (N : ℝ) := by exact_mod_cast hnat
    have h1 : 1 / (N : ℝ) ≤ ((n / N + 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hNpos hn_pos, one_mul]
      exact hreal
    linarith [div_nonneg zero_le_one hn_pos.le]
  have hhi : ∀ᶠ n : ℕ in atTop,
      ((n / N + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (N : ℝ) + 1 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnat : (n / N) * N ≤ n := Nat.div_mul_le_self n N
    have hreal : ((n / N : ℕ) : ℝ) * (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    have hdiv : ((n / N : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (N : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hNpos, one_mul]
      exact hreal
    rw [Nat.cast_add, Nat.cast_one, add_div]
    linarith
  have hlim_lo : Tendsto (fun n : ℕ ↦ 1 / (N : ℝ) - 1 / (n : ℝ)) atTop (nhds (1 / (N : ℝ))) := by
    simpa using tendsto_const_nhds.sub h0
  have hlim_hi : Tendsto (fun n : ℕ ↦ 1 / (N : ℝ) + 1 / (n : ℝ)) atTop (nhds (1 / (N : ℝ))) := by
    simpa using tendsto_const_nhds.add h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi hlo hhi

/-- For `2 ≤ r` and `r - 1 ≤ s`, the normalized singleton sequence
`(dualTuranSeq r {s} n : ℝ) / (n.choose r : ℝ)` converges to `dualTuranSeqDensity r {s}` as
`n → ∞`. -/
theorem tendsto_dualTuranSeq_singleton_div_choose {r s : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s) :
    Tendsto (fun n : ℕ ↦ (dualTuranSeq r {s} n : ℝ) / (n.choose r : ℝ))
      atTop (nhds (dualTuranSeqDensity r {s})) := by
  let f : ℕ → ℝ := fun n ↦ (dualTuranSeq r {s} n : ℝ) / (n.choose r : ℝ)
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by positivity
  have hf_le_one : ∀ n : ℕ, f n ≤ 1 := fun n ↦ by
    dsimp only [f]
    exact div_le_one_of_le₀ (by exact_mod_cast dualTuranSeq_le_choose r {s} n) (by positivity)
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ hf_le_one n⟩⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨0, eventually_atTop.mpr ⟨0, fun n _ ↦ hf_nonneg n⟩⟩
  have hbound_N : ∀ N : ℕ, max r (s + 1) ≤ N →
      limsup f atTop ≤ f N + ((r : ℝ) * ((r : ℝ) - 1)) / (2 * (N : ℝ)) := by
    intro N hN_ge
    have hNpos : 0 < N := by omega
    have hrN : r ≤ N := le_trans (le_max_left _ _) hN_ge
    have hsn : s + 1 ≤ N := le_trans (le_max_right _ _) hN_ge
    have hNchoose_pos : (0 : ℝ) < (N.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrN
    have hN_posR : (0 : ℝ) < (N : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
    have hfac2_pos : (0 : ℝ) < ((r - 2).factorial : ℝ) := by positivity
    have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := hr1_pos.le
    have hrr : (r.factorial : ℝ) = (r : ℝ) * ((r : ℝ) - 1) * ((r - 2).factorial : ℝ) := by
      have h1 : r = (r - 1) + 1 := by omega
      have h2 : r - 1 = (r - 2) + 1 := by omega
      have hnat : r.factorial = r * (r - 1) * (r - 2).factorial := by
        conv_lhs => rw [h1, Nat.factorial_succ, ← h1, h2, Nat.factorial_succ, ← h2]
        ring
      have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hcast : (r.factorial : ℝ) = ((r * (r - 1) * (r - 2).factorial : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa only [Nat.cast_mul, hr1] using hcast
    let g₁ : ℕ → ℝ := fun n ↦
      f N * ((N.choose r : ℝ) * (r.factorial : ℝ) / (N : ℝ) ^ r) *
        (((N : ℝ) * (((n / N + 1 : ℕ) : ℝ) / (n : ℝ))) ^ r /
          ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r))
    let g₂ : ℕ → ℝ := fun n ↦
      (N : ℝ) * (((n / N + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 / 2 *
        (((r - 2).factorial : ℝ) * (n.choose (r - 2) : ℝ) / (n : ℝ) ^ (r - 2)) *
        ((r : ℝ) * ((r : ℝ) - 1)) /
        ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r)
    have hle_ev : ∀ᶠ n : ℕ in atTop, f n ≤ g₁ n + g₂ n := by
      filter_upwards [eventually_ge_atTop (max N (r + 1))] with n hn
      have hNn : N ≤ n := le_trans (le_max_left _ _) hn
      have hrn : r ≤ n := hrN.trans hNn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ r := pow_pos hn_pos r
      have hn_pow2_pos : (0 : ℝ) < (n : ℝ) ^ (r - 2) := pow_pos hn_pos (r - 2)
      have hn_choose_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
      have hbd := dualTuranSeq_singleton_le_modBlowup hr hrN hs hsn hNn
      have hpow_r : (n : ℝ) ^ r = (n : ℝ) ^ (r - 2) * (n : ℝ) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hr]
      have hchoose2_le : (((n / N + 1).choose 2 : ℕ) : ℝ) ≤ ((n / N + 1 : ℕ) : ℝ) ^ 2 / 2 := by
        have hnat : 2 * (n / N + 1).choose 2 ≤ (n / N + 1) ^ 2 := by
          have h := Nat.descFactorial_le_pow (n / N + 1) 2
          rwa [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_two] at h
        have hreal : (2 : ℝ) * (((n / N + 1).choose 2 : ℕ) : ℝ) ≤ ((n / N + 1 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast hnat
        linarith
      have hg₁ : (dualTuranSeq r {s} N : ℝ) * ((n / N + 1 : ℕ) : ℝ) ^ r / (n.choose r : ℝ) =
          g₁ n := by
        dsimp only [g₁, f]
        rw [mul_pow, div_pow]
        field_simp [hNchoose_pos.ne', hN_posR.ne', hn_pos.ne', hfac_pos.ne', hn_choose_pos.ne']
      have hg₂ : (N : ℝ) * (((n / N + 1).choose 2 : ℕ) : ℝ) * (n.choose (r - 2) : ℝ) /
          (n.choose r : ℝ) ≤ g₂ n := by
        have h1 : (N : ℝ) * (((n / N + 1).choose 2 : ℕ) : ℝ) * (n.choose (r - 2) : ℝ) /
            (n.choose r : ℝ) ≤
            (N : ℝ) * (((n / N + 1 : ℕ) : ℝ) ^ 2 / 2) * (n.choose (r - 2) : ℝ) /
              (n.choose r : ℝ) := by gcongr
        refine h1.trans_eq ?_
        dsimp only [g₂]
        rw [div_pow, hpow_r, hrr]
        field_simp [hn_pos.ne', hn_pow2_pos.ne', hfac2_pos.ne', hn_choose_pos.ne', hr1_pos.ne']
      calc f n = (dualTuranSeq r {s} n : ℝ) / (n.choose r : ℝ) := rfl
        _ ≤ ((dualTuranSeq r {s} N : ℝ) * ((n / N + 1 : ℕ) : ℝ) ^ r +
              (N : ℝ) * (((n / N + 1).choose 2 : ℕ) : ℝ) * (n.choose (r - 2) : ℝ)) /
              (n.choose r : ℝ) := div_le_div_of_nonneg_right hbd hn_choose_pos.le
        _ = (dualTuranSeq r {s} N : ℝ) * ((n / N + 1 : ℕ) : ℝ) ^ r / (n.choose r : ℝ) +
              (N : ℝ) * (((n / N + 1).choose 2 : ℕ) : ℝ) * (n.choose (r - 2) : ℝ) /
                (n.choose r : ℝ) := add_div _ _ _
        _ ≤ g₁ n + g₂ n := add_le_add (le_of_eq hg₁) hg₂
    have hcoeff_le : (N.choose r : ℝ) * (r.factorial : ℝ) / (N : ℝ) ^ r ≤ 1 := by
      rw [div_le_one (pow_pos hN_posR r), mul_comm, ← Nat.cast_mul,
        ← Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast Nat.descFactorial_le_pow N r
    have hlim_g₁ : Tendsto g₁ atTop
        (nhds (f N * ((N.choose r : ℝ) * (r.factorial : ℝ) / (N : ℝ) ^ r))) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((N : ℝ) * (((n / N + 1 : ℕ) : ℝ) / (n : ℝ))) ^ r)
          atTop (nhds (((N : ℝ) * (1 / (N : ℝ))) ^ r)) :=
        ((tendsto_const_nhds.mul (tendsto_div_add_one_div N hNpos)).pow r)
      rw [mul_one_div_cancel hN_posR.ne', one_pow] at h1
      have h2 := h1.div (tendsto_factorial_mul_choose_div_pow r) one_ne_zero
      rw [div_one] at h2
      have h3 := (tendsto_const_nhds (x := f N * ((N.choose r : ℝ) * (r.factorial : ℝ) /
        (N : ℝ) ^ r))).mul h2
      simpa only [g₁, Pi.div_apply, mul_one] using h3
    have hlim_g₂ : Tendsto g₂ atTop (nhds (((r : ℝ) * ((r : ℝ) - 1)) / (2 * (N : ℝ)))) := by
      have hsq : Tendsto (fun n : ℕ ↦ (N : ℝ) * (((n / N + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 / 2)
          atTop (nhds ((N : ℝ) * (1 / (N : ℝ)) ^ 2 / 2)) :=
        ((tendsto_const_nhds.mul ((tendsto_div_add_one_div N hNpos).pow 2)).div_const 2)
      have hnum : Tendsto (fun n : ℕ ↦
          (N : ℝ) * (((n / N + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 / 2 *
            (((r - 2).factorial : ℝ) * (n.choose (r - 2) : ℝ) / (n : ℝ) ^ (r - 2)) *
            ((r : ℝ) * ((r : ℝ) - 1)))
          atTop (nhds ((N : ℝ) * (1 / (N : ℝ)) ^ 2 / 2 * 1 * ((r : ℝ) * ((r : ℝ) - 1)))) :=
        (hsq.mul (tendsto_factorial_mul_choose_div_pow (r - 2))).mul tendsto_const_nhds
      have hdiv := hnum.div (tendsto_factorial_mul_choose_div_pow r) one_ne_zero
      have hval : (N : ℝ) * (1 / (N : ℝ)) ^ 2 / 2 * 1 * ((r : ℝ) * ((r : ℝ) - 1)) / 1 =
          ((r : ℝ) * ((r : ℝ) - 1)) / (2 * (N : ℝ)) := by
        field_simp [hN_posR.ne']
      rw [hval] at hdiv
      exact hdiv
    have hlim_g : Tendsto (fun n : ℕ ↦ g₁ n + g₂ n) atTop
        (nhds (f N * ((N.choose r : ℝ) * (r.factorial : ℝ) / (N : ℝ) ^ r) +
          ((r : ℝ) * ((r : ℝ) - 1)) / (2 * (N : ℝ)))) :=
      hlim_g₁.add hlim_g₂
    have hls := (limsup_le_limsup hle_ev hbdd_ge.isCobounded_le
      hlim_g.isBoundedUnder_le).trans_eq hlim_g.limsup_eq
    have hf_prod : f N * ((N.choose r : ℝ) * (r.factorial : ℝ) / (N : ℝ) ^ r) ≤ f N * 1 :=
      mul_le_mul_of_nonneg_left hcoeff_le (hf_nonneg N)
    linarith
  have hlimsup_le_liminf : limsup f atTop ≤ liminf f atTop := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (((r : ℝ) * ((r : ℝ) - 1)) / ε)
    let N₀ := max K (max r (s + 1))
    have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hN₀_err : ((r : ℝ) * ((r : ℝ) - 1)) / (2 * (N₀ : ℝ)) ≤ ε / 2 := by
      have hK_pos : (0 : ℝ) < (K : ℝ) :=
        lt_of_le_of_lt (div_nonneg (mul_nonneg (by positivity) hr1_nn) hε.le) hK
      have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := lt_of_lt_of_le hK_pos (by exact_mod_cast le_max_left _ _)
      have h1 : ((r : ℝ) * ((r : ℝ) - 1)) / ε < (N₀ : ℝ) :=
        lt_of_lt_of_le hK (by exact_mod_cast le_max_left _ _)
      rw [div_lt_iff₀ hε] at h1
      rw [div_le_div_iff₀ (mul_pos two_pos hN₀_pos) two_pos]
      linarith
    have hlt : liminf f atTop < liminf f atTop + ε / 2 := by linarith
    obtain ⟨M, hM_ge, hM_lt⟩ :=
      (frequently_atTop.mp (frequently_lt_of_liminf_lt hbdd_le.isCobounded_ge hlt)) N₀
    have hM_max : max r (s + 1) ≤ M := (le_max_right K _).trans hM_ge
    have hM_err : ((r : ℝ) * ((r : ℝ) - 1)) / (2 * (M : ℝ)) ≤ ε / 2 := by
      have hN₀M : (N₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
      have hnum_nn : 0 ≤ (r : ℝ) * ((r : ℝ) - 1) := mul_nonneg (by positivity) hr1_nn
      have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by
        have : 0 < N₀ := lt_of_lt_of_le (by omega) (le_max_right K _)
        exact Nat.cast_pos.mpr this
      exact (div_le_div_of_nonneg_left hnum_nn (mul_pos two_pos hN₀_pos)
        (by linarith)).trans hN₀_err
    linarith [hbound_N M hM_max]
  have hconv : Tendsto f atTop (nhds (liminf f atTop)) :=
    tendsto_of_le_liminf_of_limsup_le le_rfl hlimsup_le_liminf hbdd_le hbdd_ge
  simpa [dualTuranSeqDensity_eq_of_tendsto hconv] using hconv

/-- **De Caen lower bound for singleton independence sequences**: for `2 ≤ r` and `r - 1 ≤ s`,
`1 / (s.choose (r - 1) : ℝ) ≤ dualTuranSeqDensity r {s}`. -/
theorem one_div_choose_le_dualTuranSeqDensity_singleton {r s : ℕ} (hr : 2 ≤ r)
    (hs : r - 1 ≤ s) :
    1 / (s.choose (r - 1) : ℝ) ≤ dualTuranSeqDensity r {s} := by
  rcases eq_or_lt_of_le hs with rfl | hgt
  · rw [dualTuranSeqDensity_singleton_sub_one hr, Nat.choose_self, Nat.cast_one, div_one]
  have hrs : r < s + 1 := by omega
  have hlim : Tendsto (fun n : ℕ ↦ 1 - (singleTuranNumber (complete r (Fin (s + 1))) n : ℝ) /
      (n.choose r : ℝ)) atTop
      (nhds (1 - singleTuranDensity (complete r (Fin (s + 1))))) :=
    tendsto_const_nhds.sub (tendsto_singleTuranNumber_div_choose (complete r (Fin (s + 1))))
  have hle : ∀ᶠ n : ℕ in atTop,
      1 - (singleTuranNumber (complete r (Fin (s + 1))) n : ℝ) / (n.choose r : ℝ) ≤
        (dualTuranSeq r {s} n : ℝ) / (n.choose r : ℝ) := by
    filter_upwards [eventually_ge_atTop (max r (s + 1))] with n hn
    have hrn : r ≤ n := le_trans (le_max_left _ _) hn
    have hc_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
    obtain ⟨H, hHseq, hHcard⟩ := exists_card_edges_eq_dualTuranSeq (S := {s})
      (exists_indepSeq_eq_singleton hr hs hn)
    have hHind : H.indepNum = s := by
      rw [← sum_indepSeq (by omega), hHseq, Multiset.sum_singleton]
    have hfree : ¬ (complete r (Fin (s + 1))).Embeds H.compl := by
      intro hemb
      rcases embeds_iff.mp hemb with ⟨f, hf⟩
      rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
      let I : Finset (Fin n) := Finset.univ.image f
      have hIcard : #I = s + 1 := by
        rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
      have hIind : H.IsStrongIndep I := by
        rw [isStrongIndep_iff]
        intro e he heI
        have hsub : e ⊆ Finset.univ.image f := heI
        let e₀ : Finset (Fin (s + 1)) :=
          (Finset.univ : Finset (Fin (s + 1))).filter fun i ↦ f i ∈ e
        have he₀_img : e₀.image f = e := by
          ext v
          simp only [e₀, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨i, hi, hiv⟩ ↦ hiv ▸ hi, fun hv ↦ by
            rcases mem_image.mp (hsub hv) with ⟨i, _, hi⟩
            exact ⟨i, hi.symm ▸ hv, hi⟩⟩
        have he₀_card : #e₀ = r := by
          rw [← card_image_of_injective e₀ hfinj, he₀_img, H.edge_card e he]
        have he₀_comp : e₀ ∈ (complete r (Fin (s + 1))).edges := mem_edges_complete.mpr he₀_card
        have himg_compl : e ∈ H.compl.edges :=
          he₀_img ▸ (isHom_iff.mp hfhom) e₀ he₀_comp
        exact (mem_compl_edges_iff.mp himg_compl).2 he
      have hle_ind : s + 1 ≤ H.indepNum := hIcard ▸ H.card_le_indepNum_of_isStrongIndep hIind
      omega
    have hcompl_le : #H.compl.edges ≤ singleTuranNumber (complete r (Fin (s + 1))) n :=
      card_edges_le_singleTuranNumber hfree
    have hsum : #H.edges + #H.compl.edges = n.choose r := by
      simpa [Fintype.card_fin] using H.card_edges_add_card_edges_compl
    have hreal : (n.choose r : ℝ) - (singleTuranNumber (complete r (Fin (s + 1))) n : ℝ) ≤
        (dualTuranSeq r {s} n : ℝ) := by
      have hnat' :
          n.choose r ≤ dualTuranSeq r {s} n + singleTuranNumber (complete r (Fin (s + 1))) n := by
        omega
      have hcast : (n.choose r : ℝ) ≤ (dualTuranSeq r {s} n : ℝ) +
          (singleTuranNumber (complete r (Fin (s + 1))) n : ℝ) := by exact_mod_cast hnat'
      linarith
    calc 1 - (singleTuranNumber (complete r (Fin (s + 1))) n : ℝ) / (n.choose r : ℝ)
        = ((n.choose r : ℝ) - (singleTuranNumber (complete r (Fin (s + 1))) n : ℝ)) /
            (n.choose r : ℝ) := by rw [sub_div, div_self hc_pos.ne']
      _ ≤ (dualTuranSeq r {s} n : ℝ) / (n.choose r : ℝ) :=
            div_le_div_of_nonneg_right hreal hc_pos.le
  have hdecaen := singleTuranDensity_complete_le_one_sub_inv_choose hr hrs
  have h1 : 1 - singleTuranDensity (complete r (Fin (s + 1))) ≤ dualTuranSeqDensity r {s} :=
    le_of_tendsto_of_tendsto hlim (tendsto_dualTuranSeq_singleton_div_choose hr hs) hle
  simp only [Nat.add_sub_cancel] at hdecaen
  linarith

/-- For `2 ≤ r` and `r - 1 ≤ s`, `0 < dualTuranSeqDensity r {s}`. -/
theorem dualTuranSeqDensity_singleton_pos {r s : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s) :
    0 < dualTuranSeqDensity r {s} := by
  have hpos : (0 : ℝ) < 1 / (s.choose (r - 1) : ℝ) := by
    have : 0 < s.choose (r - 1) := Nat.choose_pos hs
    positivity
  exact lt_of_lt_of_le hpos (one_div_choose_le_dualTuranSeqDensity_singleton hr hs)

end SingletonLimit

/-! ### Decomposition Theorem -/

section Decompose

private lemma nat_factorial_mul_choose_ge_pow_sub {r n m : ℕ} (hr : 1 ≤ r) (hmn : m ≤ n) :
    (r.factorial : ℝ) * (m.choose r : ℝ) ≥
      (m : ℝ) ^ r - (r : ℝ) ^ 2 * (n : ℝ) ^ (r - 1) := by
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  by_cases hmr : m < r
  · have hmR : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmr.le
    have hpow : (m : ℝ) ^ r = (m : ℝ) * (m : ℝ) ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (r - 1) :=
      pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ)) (r - 1)
    have hrr_le : (r : ℝ) ≤ (r : ℝ) * (r : ℝ) := by nlinarith
    have hle : (m : ℝ) ^ r ≤ (r : ℝ) ^ 2 * (n : ℝ) ^ (r - 1) := by
      calc (m : ℝ) ^ r = (m : ℝ) * (m : ℝ) ^ (r - 1) := hpow
        _ ≤ (r : ℝ) * (n : ℝ) ^ (r - 1) := by gcongr
        _ ≤ ((r : ℝ) * (r : ℝ)) * (n : ℝ) ^ (r - 1) := mul_le_mul_of_nonneg_right hrr_le hnn
        _ = (r : ℝ) ^ 2 * (n : ℝ) ^ (r - 1) := by ring
    have hnonneg : (0 : ℝ) ≤ (r.factorial : ℝ) * (m.choose r : ℝ) := by positivity
    linarith
  · have hrm : r ≤ m := not_lt.mp hmr
    have hdesc : ((m - r : ℝ) ^ r) ≤ (r.factorial : ℝ) * (m.choose r : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
      have hprod : ∀ k ≤ m, (m - k) ^ k ≤ m.descFactorial k := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.descFactorial_succ, pow_succ]
          have h1 : m - (k + 1) ≤ m - k := by omega
          have h2 : (m - (k + 1)) ^ k ≤ (m - k) ^ k := Nat.pow_le_pow_left h1 k
          exact Nat.mul_le_mul (h2.trans (ih (Nat.le_of_succ_le hk))) h1 |>.trans_eq (mul_comm _ _)
      have hcast : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hrm
      simpa only [Nat.cast_pow, hcast] using
        (by exact_mod_cast hprod r hrm : (((m - r) ^ r : ℕ) : ℝ) ≤ _)
    have hdiff : ∀ k : ℕ, (m : ℝ) ^ k - ((m : ℝ) - (r : ℝ)) ^ k ≤
        (k : ℝ) * (r : ℝ) * (n : ℝ) ^ (k - 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hsub_nn : 0 ≤ (m : ℝ) - (r : ℝ) := by
          have : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
          linarith
        have h1 : (m : ℝ) ^ (k + 1) - ((m : ℝ) - (r : ℝ)) ^ (k + 1) =
            (r : ℝ) * (m : ℝ) ^ k +
              ((m : ℝ) - (r : ℝ)) * ((m : ℝ) ^ k - ((m : ℝ) - (r : ℝ)) ^ k) := by
          ring
        have h2 : (r : ℝ) * (m : ℝ) ^ k ≤ (r : ℝ) * (n : ℝ) ^ k := by gcongr
        have h3 : ((m : ℝ) - (r : ℝ)) * ((m : ℝ) ^ k - ((m : ℝ) - (r : ℝ)) ^ k) ≤
            (n : ℝ) * ((k : ℝ) * (r : ℝ) * (n : ℝ) ^ (k - 1)) := by
          refine mul_le_mul (by linarith [show (0 : ℝ) ≤ (r : ℝ) from by positivity]) ih
            (sub_nonneg.mpr (pow_le_pow_left₀ hsub_nn (by linarith) k)) (Nat.cast_nonneg n)
        have h4 : (n : ℝ) * ((k : ℝ) * (r : ℝ) * (n : ℝ) ^ (k - 1)) ≤
            (k : ℝ) * (r : ℝ) * (n : ℝ) ^ k := by
          cases k with
          | zero => simp
          | succ k' =>
            simp only [Nat.add_sub_cancel]
            rw [show (k' + 1 : ℕ) = k' + 1 from rfl, pow_succ]
            nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ)) k']
        rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        linarith
    have hdiff_r := hdiff r
    linarith [show (r : ℝ) * (r : ℝ) * (n : ℝ) ^ (r - 1) = (r : ℝ) ^ 2 * (n : ℝ) ^ (r - 1) by ring]

private lemma tendsto_choose_div_choose_of_tendsto_div {r : ℕ}
    {n_ : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (hlim : Tendsto (fun n : ℕ ↦ (n_ n : ℝ) / (n : ℝ)) atTop (nhds p)) :
    Tendsto n_ atTop atTop ∧
      Tendsto (fun n : ℕ ↦ ((n_ n).choose r : ℝ) / (n.choose r : ℝ)) atTop (nhds (p ^ r)) := by
  have htop : Tendsto n_ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hlt : ∀ᶠ n : ℕ in atTop, (p / 2) < (n_ n : ℝ) / (n : ℝ) :=
      hlim.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨M, hM⟩ := exists_nat_gt ((b : ℝ) / (p / 2))
    obtain ⟨K, hK⟩ := eventually_atTop.mp hlt
    refine ⟨max K (max M 1), fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (le_trans (le_max_right _ _) ((le_max_right K _).trans hn))
    have h1 : (b : ℝ) / (p / 2) < (n : ℝ) :=
      lt_of_lt_of_le hM (by exact_mod_cast le_trans (le_max_left _ _) ((le_max_right K _).trans hn))
    have h2 : (b : ℝ) < (n : ℝ) * (p / 2) := (div_lt_iff₀ (by positivity)).mp h1
    have h3 : (n : ℝ) * (p / 2) < (n_ n : ℝ) := by
      rw [mul_comm]
      exact (lt_div_iff₀ hn_pos).mp (hK n (le_trans (le_max_left _ _) hn))
    exact_mod_cast (h2.trans h3).le
  refine ⟨htop, ?_⟩
  have hmain : Tendsto (fun n : ℕ ↦
      ((r.factorial : ℝ) * ((n_ n).choose r : ℝ) / (n_ n : ℝ) ^ r) *
      ((n_ n : ℝ) / (n : ℝ)) ^ r /
      ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r)) atTop (nhds (1 * p ^ r / 1)) :=
    (((tendsto_factorial_mul_choose_div_pow r).comp htop).mul (hlim.pow r)).div
      (tendsto_factorial_mul_choose_div_pow r) one_ne_zero
  rw [one_mul, div_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop (max r 1), htop.eventually_ge_atTop (max r 1)] with
    n hn hfn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hn)
  have hfn_pos : (0 : ℝ) < (n_ n : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hfn)
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  have hc_pos : (0 : ℝ) < (n.choose r : ℝ) :=
    by exact_mod_cast Nat.choose_pos (le_trans (le_max_left _ _) hn)
  rw [div_pow]
  field_simp [hn_pos.ne', hfn_pos.ne', hfac_pos.ne', hc_pos.ne']

private lemma tendsto_nat_choose_atTop {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦ (n.choose r : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨K, hK⟩ := exists_nat_gt (b * (r.factorial : ℝ))
  refine ⟨max K (max (r ^ 2 + 1) r), fun n hn ↦ ?_⟩
  have hKn : K ≤ n := le_trans (le_max_left _ _) hn
  have hr2n : r ^ 2 + 1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hge := nat_factorial_mul_choose_ge_pow_sub (by omega : 1 ≤ r) (le_refl n)
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow1 : (n : ℝ) ≤ (n : ℝ) ^ (r - 1) := by
    have := pow_le_pow_right₀ hn1 (by omega : 1 ≤ r - 1)
    simpa using this
  have hsub1 : (1 : ℝ) ≤ (n : ℝ) - (r : ℝ) ^ 2 := by
    have : (r : ℝ) ^ 2 + 1 ≤ (n : ℝ) := by exact_mod_cast hr2n
    linarith
  have hpow : (n : ℝ) ^ r = (n : ℝ) * (n : ℝ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
  have hpow_fac : (n : ℝ) ^ r - (r : ℝ) ^ 2 * (n : ℝ) ^ (r - 1) =
      (n : ℝ) ^ (r - 1) * ((n : ℝ) - (r : ℝ) ^ 2) := by
    rw [hpow]; ring
  have hprod : (n : ℝ) ≤ (r.factorial : ℝ) * (n.choose r : ℝ) := by
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ (r - 1) * ((n : ℝ) - (r : ℝ) ^ 2) := by
      nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ)) (r - 1)]
    linarith
  have hK' : b * (r.factorial : ℝ) < (n : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hKn)
  have hlt_fac : b * (r.factorial : ℝ) < (n.choose r : ℝ) * (r.factorial : ℝ) := by
    nlinarith
  exact (lt_of_mul_lt_mul_right hlt_fac hfac_pos.le).le

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {L : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (L i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact tendsto_const_nhds
  | @insert a s has ih =>
    simp only [sum_insert has]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- **Decomposition theorem (, indexed form)**: for `2 ≤ r`, `0 < m`,
and `s : Fin m → ℕ` with `∀ i, r - 1 ≤ s i`, letting `t i := dualTuranSeqDensity r {s i}`, the
normalized sequence `(dualTuranSeq r (∑ i, {s i}) n : ℝ) / (n.choose r : ℝ)` converges to
`(∑ i, (t i) ^ (-(1 : ℝ) / ((r : ℝ) - 1))) ^ (-(r : ℝ) + 1)`. -/
theorem tendsto_dualTuranSeq_sum_singleton_div_choose {r m : ℕ} (hr : 2 ≤ r) (hm : 0 < m)
    {s : Fin m → ℕ} (hs : ∀ i, r - 1 ≤ s i) :
    Tendsto (fun n : ℕ ↦ (dualTuranSeq r (∑ i : Fin m, {s i}) n : ℝ) / (n.choose r : ℝ))
      atTop (nhds ((∑ i : Fin m, (dualTuranSeqDensity r {s i}) ^
        (-(1 : ℝ) / ((r : ℝ) - 1))) ^ (-(r : ℝ) + 1))) := by
  let S : Multiset ℕ := ∑ i : Fin m, {s i}
  let f : ℕ → ℝ := fun n ↦ (dualTuranSeq r S n : ℝ) / (n.choose r : ℝ)
  let t : Fin m → ℝ := fun i ↦ dualTuranSeqDensity r {s i}
  have ht_pos : ∀ i, 0 < t i := fun i ↦ dualTuranSeqDensity_singleton_pos hr (hs i)
  have ht_le_one : ∀ i, t i ≤ 1 := fun i ↦
    le_of_tendsto (tendsto_dualTuranSeq_singleton_div_choose hr (hs i))
      (Eventually.of_forall fun n ↦
        div_le_one_of_le₀ (by exact_mod_cast dualTuranSeq_le_choose r {s i} n) (by positivity))
  let c : Fin m → ℝ := fun i ↦ (t i) ^ (-(1 : ℝ) / ((r : ℝ) - 1))
  let C : ℝ := ∑ i, c i
  have hc_pos : ∀ i, 0 < c i := fun i ↦ Real.rpow_pos_of_pos (ht_pos i) _
  let i₀ : Fin m := ⟨0, hm⟩
  have hC_pos : 0 < C := sum_pos (fun i _ ↦ hc_pos i) (univ_nonempty_iff.mpr ⟨i₀⟩)
  let p : Fin m → ℝ := fun i ↦ c i / C
  have hp_pos : ∀ i, 0 < p i := fun i ↦ div_pos (hc_pos i) hC_pos
  have hp_sum : ∑ i : Fin m, p i = 1 := by
    simp only [p, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hC_pos.ne'
  let L : ℝ := C ^ (-(r : ℝ) + 1)
  have hL_eq : L = ∑ i : Fin m, t i * (p i) ^ r := by
    have hcr : ∀ i : Fin m, t i * (c i) ^ r = c i := fun i ↦ by
      have hr1 : (r : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      have htc : c i ^ (-(r : ℝ) + 1) = t i := by
        dsimp only [c]
        rw [← Real.rpow_mul (ht_pos i).le]
        have hexp : (-(1 : ℝ) / ((r : ℝ) - 1)) * (-(r : ℝ) + 1) = 1 := by
          field_simp [hr1]; ring
        rw [hexp, Real.rpow_one]
      rw [← htc, ← Real.rpow_natCast (c i) r, ← Real.rpow_add (hc_pos i)]
      have hexp : (-(r : ℝ) + 1) + (r : ℝ) = 1 := by ring
      rw [hexp, Real.rpow_one]
    calc L = C ^ (-(r : ℝ) + 1) := rfl
      _ = C ^ (1 : ℝ) / C ^ (r : ℝ) := by
          rw [← Real.rpow_sub hC_pos]
          congr 1; ring
      _ = (∑ i : Fin m, c i) / C ^ r := by rw [Real.rpow_one, Real.rpow_natCast]
      _ = (∑ i : Fin m, t i * (c i) ^ r) / C ^ r := by
          congr 1; exact sum_congr rfl fun i _ ↦ (hcr i).symm
      _ = ∑ i : Fin m, t i * (p i) ^ r := by
          simp_rw [p, div_pow, ← mul_div_assoc, div_eq_mul_inv, ← sum_mul]
  let n_alloc : Fin m → ℕ → ℕ := fun i n ↦
    if i = i₀ then n - ∑ j ∈ univ.erase i₀, Nat.floor ((n : ℝ) * p j)
    else Nat.floor ((n : ℝ) * p i)
  have hupper : ∀ᶠ n : ℕ in atTop,
      f n ≤ ∑ i : Fin m, (dualTuranSeq r {s i} (n_alloc i n) : ℝ) / (n.choose r : ℝ) := by
    have hM_ev : ∀ i : Fin m, ∀ᶠ n : ℕ in atTop,
        max r (s i + 1) ≤ Nat.floor ((n : ℝ) * p i) := fun i ↦ by
      rw [eventually_atTop]
      obtain ⟨N, hN⟩ := exists_nat_gt (((max r (s i + 1) : ℕ) : ℝ) / p i)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg n) (hp_pos i).le)]
      have h1 : ((max r (s i + 1) : ℕ) : ℝ) / p i < (n : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast hn)
      exact ((div_lt_iff₀ (hp_pos i)).mp h1).le
    filter_upwards [eventually_all.mpr hM_ev, eventually_ge_atTop (max r 1)] with n hfloor hn1
    have hfloor_sum : ∑ j : Fin m, Nat.floor ((n : ℝ) * p j) ≤ n := by
      have h1 : (∑ j : Fin m, (Nat.floor ((n : ℝ) * p j) : ℝ)) ≤
          ∑ j : Fin m, (n : ℝ) * p j :=
        sum_le_sum fun j _ ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hp_pos j).le)
      have h2 : ∑ j : Fin m, (n : ℝ) * p j = (n : ℝ) := by
        rw [← mul_sum, hp_sum, mul_one]
      exact_mod_cast h1.trans_eq h2
    have hsum_n : ∑ i : Fin m, n_alloc i n = n := by
      rw [← add_sum_erase _ _ (mem_univ i₀)]
      have hrest : ∑ j ∈ univ.erase i₀, n_alloc j n =
          ∑ j ∈ univ.erase i₀, Nat.floor ((n : ℝ) * p j) :=
        sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun hEq ↦ absurd hEq (ne_of_mem_erase hj)
      have hi₀_val : n_alloc i₀ n = n - ∑ j ∈ univ.erase i₀, Nat.floor ((n : ℝ) * p j) :=
        ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne
      have hle_n : ∑ j ∈ univ.erase i₀, Nat.floor ((n : ℝ) * p j) ≤ n :=
        (sum_le_sum_of_subset (erase_subset i₀ univ)).trans hfloor_sum
      rw [hi₀_val, hrest, Nat.sub_add_cancel hle_n]
    have hn_ge : ∀ i : Fin m, max r (s i + 1) ≤ n_alloc i n := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        have hi₀_val : n_alloc i₀ n = n - ∑ j ∈ univ.erase i₀, Nat.floor ((n : ℝ) * p j) :=
          ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne
        rw [hi₀_val]
        have hsplit := add_sum_erase univ (fun j ↦ Nat.floor ((n : ℝ) * p j)) (mem_univ i₀)
        have := hfloor i₀
        omega
      · have hval : n_alloc i n = Nat.floor ((n : ℝ) * p i) :=
          ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hi
        rw [hval]
        exact hfloor i
    have hex_comp : ∀ i : Fin m,
        ∃ H_ : UniformHypergraph r (Fin (n_alloc i n)),
          indepSeq H_ = {s i} ∧ #H_.edges = dualTuranSeq r {s i} (n_alloc i n) := fun i ↦
      exists_card_edges_eq_dualTuranSeq (exists_indepSeq_eq_singleton hr (hs i) (hn_ge i))
    let H_ : ∀ i : Fin m, UniformHypergraph r (Fin (n_alloc i n)) := fun i ↦ (hex_comp i).choose
    let H : UniformHypergraph r (Fin n) := (disjointUnionFin H_).mapEquiv (finCongr hsum_n)
    have hHind : indepSeq H = S := by
      rw [← iso_indepSeq_eq ((disjointUnionFin H_).isoMapEquiv (finCongr hsum_n)),
        indepSeq_disjointUnionFin (by omega)]
      exact sum_congr rfl fun i _ ↦ (hex_comp i).choose_spec.1
    have hHedges : #H.edges = ∑ i : Fin m, dualTuranSeq r {s i} (n_alloc i n) := by
      rw [card_edges_mapEquiv, card_edges_disjointUnionFin (by omega)]
      exact sum_congr rfl fun i _ ↦ (hex_comp i).choose_spec.2
    have hle_seq : (dualTuranSeq r S n : ℝ) ≤
        ∑ i : Fin m, (dualTuranSeq r {s i} (n_alloc i n) : ℝ) := by
      have hnat : dualTuranSeq r S n ≤ #H.edges := by
        simpa [Fintype.card_fin] using dualTuranSeq_le_card_edges hHind
      rw [hHedges] at hnat
      exact_mod_cast hnat
    have hc_pos : (0 : ℝ) < (n.choose r : ℝ) :=
      by exact_mod_cast Nat.choose_pos (le_trans (le_max_left _ _) hn1)
    simp_rw [div_eq_mul_inv, ← sum_mul]
    exact mul_le_mul_of_nonneg_right hle_seq (inv_nonneg.mpr hc_pos.le)
  have hupper_lim :
      Tendsto (fun n : ℕ ↦ ∑ i : Fin m, (dualTuranSeq r {s i} (n_alloc i n) : ℝ) /
        (n.choose r : ℝ)) atTop (nhds L) := by
    rw [hL_eq]
    refine tendsto_finset_sum_atTop univ fun i _ ↦ ?_
    have hratio : Tendsto (fun n : ℕ ↦ (n_alloc i n : ℝ) / (n : ℝ)) atTop (nhds (p i)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (m : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hlo : ∀ᶠ n : ℕ in atTop,
          p i - (m : ℝ) / (n : ℝ) ≤ (n_alloc i n : ℝ) / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have h1 : (n : ℝ) * p i - 1 ≤ (n_alloc i n : ℝ) := by
          by_cases hi : i = i₀
          · subst hi
            have hle_sum : ∑ j ∈ univ.erase i₀, (Nat.floor ((n : ℝ) * p j) : ℝ) ≤
                ∑ j ∈ univ.erase i₀, (n : ℝ) * p j :=
              sum_le_sum fun j _ ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hp_pos j).le)
            have hsum_er : ∑ j ∈ univ.erase i₀, (n : ℝ) * p j = (n : ℝ) - (n : ℝ) * p i₀ := by
              have h1 := add_sum_erase univ (fun j ↦ (n : ℝ) * p j) (mem_univ i₀)
              have h2 : ∑ j : Fin m, (n : ℝ) * p j = (n : ℝ) := by rw [← mul_sum, hp_sum, mul_one]
              linarith
            have hsub_le : ∑ j ∈ univ.erase i₀, Nat.floor ((n : ℝ) * p j) ≤ n := by
              have hnonneg : (0 : ℝ) ≤ (n : ℝ) * p i₀ :=
                mul_nonneg (Nat.cast_nonneg n) (hp_pos i₀).le
              have : (∑ j ∈ univ.erase i₀, (Nat.floor ((n : ℝ) * p j) : ℝ)) ≤ (n : ℝ) :=
                hle_sum.trans (by linarith)
              exact_mod_cast this
            have hi₀_val : n_alloc i₀ n = n - ∑ j ∈ univ.erase i₀, Nat.floor ((n : ℝ) * p j) :=
              ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne
            rw [hi₀_val, Nat.cast_sub hsub_le, Nat.cast_sum]
            linarith
          · have hval : n_alloc i n = Nat.floor ((n : ℝ) * p i) :=
              ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hi
            rw [hval]
            exact (Nat.sub_one_lt_floor _).le
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
        have hmul : (m : ℝ) / (n : ℝ) * (n : ℝ) = (m : ℝ) := div_mul_cancel₀ (m : ℝ) hn_pos.ne'
        nlinarith
      have hhi : ∀ᶠ n : ℕ in atTop,
          (n_alloc i n : ℝ) / (n : ℝ) ≤ p i + (m : ℝ) / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have h1 : (n_alloc i n : ℝ) ≤ (n : ℝ) * p i + (m : ℝ) := by
          by_cases hi : i = i₀
          · subst hi
            have hlt_sum : ∑ j ∈ univ.erase i₀, ((n : ℝ) * p j - 1) ≤
                ∑ j ∈ univ.erase i₀, (Nat.floor ((n : ℝ) * p j) : ℝ) :=
              sum_le_sum fun j _ ↦ (Nat.sub_one_lt_floor _).le
            have hsum_er : ∑ j ∈ univ.erase i₀, ((n : ℝ) * p j - 1) =
                (n : ℝ) - (n : ℝ) * p i₀ - ((m - 1 : ℕ) : ℝ) := by
              have h1 := add_sum_erase univ (fun j ↦ (n : ℝ) * p j) (mem_univ i₀)
              have h2 : ∑ j : Fin m, (n : ℝ) * p j = (n : ℝ) := by rw [← mul_sum, hp_sum, mul_one]
              rw [sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ i₀), card_univ,
                Fintype.card_fin, nsmul_eq_mul, mul_one]
              linarith
            have hsub_le : ∑ j ∈ univ.erase i₀, Nat.floor ((n : ℝ) * p j) ≤ n := by
              have hle_sum : ∑ j ∈ univ.erase i₀, (Nat.floor ((n : ℝ) * p j) : ℝ) ≤
                  ∑ j ∈ univ.erase i₀, (n : ℝ) * p j :=
                sum_le_sum fun j _ ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hp_pos j).le)
              have h1 := add_sum_erase univ (fun j ↦ (n : ℝ) * p j) (mem_univ i₀)
              have h2 : ∑ j : Fin m, (n : ℝ) * p j = (n : ℝ) := by rw [← mul_sum, hp_sum, mul_one]
              have hnonneg : (0 : ℝ) ≤ (n : ℝ) * p i₀ :=
                mul_nonneg (Nat.cast_nonneg n) (hp_pos i₀).le
              have : (∑ j ∈ univ.erase i₀, (Nat.floor ((n : ℝ) * p j) : ℝ)) ≤ (n : ℝ) :=
                hle_sum.trans (by linarith)
              exact_mod_cast this
            have hi₀_val : n_alloc i₀ n = n - ∑ j ∈ univ.erase i₀, Nat.floor ((n : ℝ) * p j) :=
              ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne
            rw [hi₀_val, Nat.cast_sub hsub_le, Nat.cast_sum]
            have hm1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
            linarith
          · have hval : n_alloc i n = Nat.floor ((n : ℝ) * p i) :=
              ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hi
            rw [hval]
            exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hp_pos i).le)).trans
              (le_add_of_nonneg_right (Nat.cast_nonneg m))
        rw [div_le_iff₀ hn_pos]
        nlinarith [div_mul_cancel₀ (m : ℝ) hn_pos.ne']
      have hlim_lo : Tendsto (fun n : ℕ ↦ p i - (m : ℝ) / (n : ℝ)) atTop (nhds (p i)) := by
        simpa using tendsto_const_nhds.sub h0
      have hlim_hi : Tendsto (fun n : ℕ ↦ p i + (m : ℝ) / (n : ℝ)) atTop (nhds (p i)) := by
        simpa using tendsto_const_nhds.add h0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi hlo hhi
    obtain ⟨htop, hchoose⟩ :=
      tendsto_choose_div_choose_of_tendsto_div (hp_pos i) hratio
    have hdens := (tendsto_dualTuranSeq_singleton_div_choose hr (hs i)).comp htop
    have hprod := hdens.mul hchoose
    refine hprod.congr' ?_
    filter_upwards [htop.eventually_ge_atTop r, eventually_ge_atTop r] with n hn_alloc hn
    have hc_pos : (0 : ℝ) < ((n_alloc i n).choose r : ℝ) := by
      exact_mod_cast Nat.choose_pos hn_alloc
    dsimp only [Function.comp_apply]
    field_simp [hc_pos.ne']
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by positivity
  have hf_le_one : ∀ n : ℕ, f n ≤ 1 := fun n ↦ by
    dsimp only [f]
    exact div_le_one_of_le₀ (by exact_mod_cast dualTuranSeq_le_choose r S n) (by positivity)
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ hf_le_one n⟩⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨0, eventually_atTop.mpr ⟨0, fun n _ ↦ hf_nonneg n⟩⟩
  have hlimsup_le : limsup f atTop ≤ L :=
    (limsup_le_limsup hupper hbdd_ge.isCobounded_le
      hupper_lim.isBoundedUnder_le).trans_eq hupper_lim.limsup_eq
  have hliminf_ge : L ≤ liminf f atTop := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    let δ := ε / (3 * (m : ℝ))
    have hδ_pos : 0 < δ := by positivity
    have hM_ex : ∀ i : Fin m, ∃ M : ℕ, ∀ k : ℕ, M ≤ k →
        t i - δ ≤ (dualTuranSeq r {s i} k : ℝ) / (k.choose r : ℝ) := fun i ↦ by
      have hev := (tendsto_dualTuranSeq_singleton_div_choose hr (hs i)).eventually
        (Ici_mem_nhds (by linarith : t i - δ < t i))
      exact eventually_atTop.mp hev
    let M₀ : ℕ := max r (Finset.univ.sup fun i : Fin m ↦ (hM_ex i).choose)
    have hM₀_ge : ∀ i : Fin m, (hM_ex i).choose ≤ M₀ := fun i ↦
      (le_sup (f := fun j ↦ (hM_ex j).choose) (mem_univ i)).trans (le_max_right _ _)
    have hterm1_lim : Tendsto (fun n : ℕ ↦ ((m : ℝ) * (M₀ : ℝ) ^ r) / (n.choose r : ℝ))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_nat_choose_atTop hr)
    have hterm2_lim : Tendsto (fun n : ℕ ↦
        ((m : ℝ) * (r : ℝ) ^ 2 / (n : ℝ)) /
          ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r)) atTop (nhds 0) := by
      have hnum : Tendsto (fun n : ℕ ↦ ((m : ℝ) * (r : ℝ) ^ 2) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hdiv := hnum.div (tendsto_factorial_mul_choose_div_pow r) one_ne_zero
      rw [zero_div] at hdiv
      exact hdiv
    have hev_t1 := hterm1_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3))
    have hev_t2 := hterm2_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3))
    have hev_ex : ∀ᶠ n : ℕ in atTop, ∃ H : UniformHypergraph r (Fin n), indepSeq H = S := by
      have hS_adm : IsAdmissibleSeq r S := by
        rw [isAdmissibleSeq_iff]
        refine ⟨fun s' hs' ↦ ?_, s i₀, ?_, hs i₀⟩
        · rcases Multiset.mem_sum.mp hs' with ⟨i, _, hi⟩
          rw [Multiset.mem_singleton] at hi
          exact Or.inr (hi ▸ hs i)
        · exact Multiset.mem_sum.mpr ⟨i₀, mem_univ i₀, Multiset.mem_singleton_self _⟩
      exact exists_indepSeq_eq_of_isAdmissibleSeq hr hS_adm
    have hlim_ev : ∀ᶠ n : ℕ in atTop, L - ε ≤ f n := by
      filter_upwards [eventually_ge_atTop (max r 1), hev_t1, hev_t2, hev_ex] with
        n hn ht1 ht2 hex
      have hrn : r ≤ n := le_trans (le_max_left _ _) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hn)
      have hc_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
      have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
      obtain ⟨H, hHseq, hHcard⟩ := exists_card_edges_eq_dualTuranSeq hex
      obtain ⟨n_, H_, hsum_n, hS_, hE_⟩ := exists_family_of_indepSeq_eq_sum (by omega) hHseq
      have hn_pos_i : ∀ i : Fin m, 1 ≤ n_ i := fun i ↦ by
        have h1 : (indepSeq (H_ i)).card = 1 := by rw [hS_ i, Multiset.card_singleton]
        have h2 := componentCount_le_card (H_ i)
        rw [← card_indepSeq, h1, Fintype.card_fin] at h2
        exact h2
      have hni_le_n : ∀ i : Fin m, n_ i ≤ n := fun i ↦
        hsum_n ▸ single_le_sum (f := n_) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      have hcomp_lb : ∀ i : Fin m,
          t i * ((n_ i).choose r : ℝ) / (n.choose r : ℝ) - δ -
            (M₀ : ℝ) ^ r / (n.choose r : ℝ) ≤
            (dualTuranSeq r {s i} (n_ i) : ℝ) / (n.choose r : ℝ) := fun i ↦ by
        by_cases hM : (hM_ex i).choose ≤ n_ i
        · have h1 := (hM_ex i).choose_spec (n_ i) hM
          have hni_choose_pos : 0 ≤ ((n_ i).choose r : ℝ) := by positivity
          have h2 : (t i - δ) * ((n_ i).choose r : ℝ) ≤ (dualTuranSeq r {s i} (n_ i) : ℝ) := by
            rcases Nat.eq_zero_or_pos ((n_ i).choose r) with h0 | hpos
            · rw [h0, Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _
            · exact (le_div_iff₀ (Nat.cast_pos.mpr hpos)).mp h1
          have hle_choose : ((n_ i).choose r : ℝ) ≤ (n.choose r : ℝ) :=
            by exact_mod_cast Nat.choose_le_choose r (hni_le_n i)
          have h3 : t i * ((n_ i).choose r : ℝ) - δ * (n.choose r : ℝ) ≤
              (dualTuranSeq r {s i} (n_ i) : ℝ) := by
            nlinarith
          have h4 := div_le_div_of_nonneg_right h3 hc_pos.le
          rw [sub_div, mul_div_cancel_right₀ _ hc_pos.ne'] at h4
          have h5 : (0 : ℝ) ≤ (M₀ : ℝ) ^ r / (n.choose r : ℝ) := by positivity
          linarith
        · have hlt_M : n_ i ≤ M₀ := (not_le.mp hM).le.trans (hM₀_ge i)
          have hchoose_le : ((n_ i).choose r : ℝ) ≤ (M₀ : ℝ) ^ r := by
            have h1 : (n_ i).choose r ≤ (n_ i) ^ r := by
              have h := Nat.descFactorial_le_pow (n_ i) r
              rw [Nat.descFactorial_eq_factorial_mul_choose] at h
              exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)).trans h
            exact (by exact_mod_cast h1 : ((n_ i).choose r : ℝ) ≤ (n_ i : ℝ) ^ r).trans
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hlt_M) r)
          have h1 : t i * ((n_ i).choose r : ℝ) ≤ (M₀ : ℝ) ^ r := by
            calc t i * ((n_ i).choose r : ℝ) ≤ 1 * ((n_ i).choose r : ℝ) :=
                  mul_le_mul_of_nonneg_right (ht_le_one i) (by positivity)
              _ = ((n_ i).choose r : ℝ) := one_mul _
              _ ≤ (M₀ : ℝ) ^ r := hchoose_le
          have h2 : t i * ((n_ i).choose r : ℝ) / (n.choose r : ℝ) -
              (M₀ : ℝ) ^ r / (n.choose r : ℝ) ≤ 0 := by
            rw [← sub_div]
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) hc_pos.le
          have h3 : (0 : ℝ) ≤ (dualTuranSeq r {s i} (n_ i) : ℝ) / (n.choose r : ℝ) := by
            positivity
          linarith
      have hchoose_lb : ∀ i : Fin m,
          ((n_ i : ℝ) / (n : ℝ)) ^ r -
            ((r : ℝ) ^ 2 / (n : ℝ)) /
              ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r) ≤
            ((n_ i).choose r : ℝ) / (n.choose r : ℝ) := fun i ↦ by
        have hge := nat_factorial_mul_choose_ge_pow_sub (by omega : 1 ≤ r) (hni_le_n i)
        have hfac_choose_le : (r.factorial : ℝ) * (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by
          rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact_mod_cast Nat.descFactorial_le_pow n r
        have h1 : (n_ i : ℝ) ^ r / ((r.factorial : ℝ) * (n.choose r : ℝ)) ≥
            (n_ i : ℝ) ^ r / (n : ℝ) ^ r :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hfac_pos hc_pos) hfac_choose_le
        have h2 : ((n_ i).choose r : ℝ) / (n.choose r : ℝ) =
            ((r.factorial : ℝ) * ((n_ i).choose r : ℝ)) /
              ((r.factorial : ℝ) * (n.choose r : ℝ)) := by
          field_simp [hfac_pos.ne']
        have h3 : ((r : ℝ) ^ 2 * (n : ℝ) ^ (r - 1)) / ((r.factorial : ℝ) * (n.choose r : ℝ)) =
            ((r : ℝ) ^ 2 / (n : ℝ)) / ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r) := by
          have hpow : (n : ℝ) ^ r = (n : ℝ) * (n : ℝ) ^ (r - 1) := by
            conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
          rw [hpow]
          field_simp [hn_pos.ne', (pow_pos hn_pos (r - 1)).ne', hfac_pos.ne', hc_pos.ne']
        rw [div_pow, h2]
        have h4 := div_le_div_of_nonneg_right hge (mul_pos hfac_pos hc_pos).le
        rw [sub_div] at h4
        linarith
      let q : Fin m → ℝ := fun i ↦ (n_ i : ℝ) / (n : ℝ)
      have hq_pos : ∀ i, 0 < q i := fun i ↦ div_pos (by exact_mod_cast hn_pos_i i) hn_pos
      have hq_sum : ∑ i : Fin m, q i = 1 := by
        simp only [q, div_eq_mul_inv, ← sum_mul]
        have : (∑ i : Fin m, (n_ i : ℝ)) = (n : ℝ) := by exact_mod_cast hsum_n
        rw [this]
        exact mul_inv_cancel₀ hn_pos.ne'
      have hq_le : ∀ i, q i ≤ 1 := fun i ↦
        (single_le_sum (fun j _ ↦ (hq_pos j).le) (mem_univ i)).trans_eq hq_sum
      have hjensen : L ≤ ∑ i : Fin m, t i * (q i) ^ r := by
        simpa [L, C, c] using weighted_jensen_rpow_le hr ht_pos hq_pos hq_le hq_sum
      have hsum_edges : (∑ i : Fin m, (dualTuranSeq r {s i} (n_ i) : ℝ)) ≤
          (dualTuranSeq r S n : ℝ) := by
        have hnat : ∑ i : Fin m, dualTuranSeq r {s i} (n_ i) ≤ #H.edges := by
          rw [hE_]
          refine sum_le_sum fun i _ ↦ ?_
          simpa [Fintype.card_fin] using dualTuranSeq_le_card_edges (hS_ i)
        rw [hHcard] at hnat
        exact_mod_cast hnat
      have hfn_ge : ∑ i : Fin m, (dualTuranSeq r {s i} (n_ i) : ℝ) / (n.choose r : ℝ) ≤ f n := by
        dsimp only [f]
        simp_rw [div_eq_mul_inv, ← sum_mul]
        exact mul_le_mul_of_nonneg_right hsum_edges (inv_nonneg.mpr hc_pos.le)
      have hterm_ge : ∀ i : Fin m,
          t i * (q i) ^ r - δ - (M₀ : ℝ) ^ r / (n.choose r : ℝ) -
            ((r : ℝ) ^ 2 / (n : ℝ)) / ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r) ≤
            (dualTuranSeq r {s i} (n_ i) : ℝ) / (n.choose r : ℝ) := fun i ↦ by
        have h1 := hcomp_lb i
        have h2 : t i * (q i) ^ r - t i * (((r : ℝ) ^ 2 / (n : ℝ)) /
            ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r)) ≤
            t i * ((n_ i).choose r : ℝ) / (n.choose r : ℝ) := by
          have h2' := mul_le_mul_of_nonneg_left (hchoose_lb i) (ht_pos i).le
          rw [mul_sub, ← mul_div_assoc _ ((n_ i).choose r : ℝ) (n.choose r : ℝ)] at h2'
          exact h2'
        have h3 : t i * (((r : ℝ) ^ 2 / (n : ℝ)) /
            ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r)) ≤
            1 * (((r : ℝ) ^ 2 / (n : ℝ)) /
              ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r)) :=
          mul_le_mul_of_nonneg_right (ht_le_one i) (by positivity)
        linarith
      have hsum_lb := sum_le_sum fun i (_ : i ∈ univ) ↦ hterm_ge i
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lb
      have hmδ : (m : ℝ) * δ = ε / 3 := by dsimp only [δ]; field_simp [hm_pos.ne']
      have ht1' : (m : ℝ) * ((M₀ : ℝ) ^ r / (n.choose r : ℝ)) < ε / 3 := by
        simpa only [mul_div_assoc] using ht1
      have ht2' : (m : ℝ) * (((r : ℝ) ^ 2 / (n : ℝ)) /
          ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r)) < ε / 3 := by
        have heq : (m : ℝ) * (((r : ℝ) ^ 2 / (n : ℝ)) /
            ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r)) =
            ((m : ℝ) * (r : ℝ) ^ 2 / (n : ℝ)) /
              ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r) := by ring
        rw [heq]
        exact ht2
      linarith
    have h1 : L - ε ≤ liminf f atTop := le_liminf_of_le hbdd_le.isCobounded_ge hlim_ev
    linarith
  exact tendsto_of_le_liminf_of_limsup_le hliminf_ge hlimsup_le hbdd_le hbdd_ge

/-- **Decomposition theorem (, indexed density identity)**: for `2 ≤ r`,
`0 < m`, and `s : Fin m → ℕ` with `∀ i, r - 1 ≤ s i`, `dualTuranSeqDensity r (∑ i, {s i}) =
(∑ i, (dualTuranSeqDensity r {s i}) ^ (-1 / (r - 1))) ^ (-(r : ℝ) + 1)`. -/
theorem dualTuranSeqDensity_sum_singleton {r m : ℕ} (hr : 2 ≤ r) (hm : 0 < m)
    {s : Fin m → ℕ} (hs : ∀ i, r - 1 ≤ s i) :
    dualTuranSeqDensity r (∑ i : Fin m, {s i}) =
      (∑ i : Fin m, (dualTuranSeqDensity r {s i}) ^ (-(1 : ℝ) / ((r : ℝ) - 1))) ^
        (-(r : ℝ) + 1) :=
  dualTuranSeqDensity_eq_of_tendsto (tendsto_dualTuranSeq_sum_singleton_div_choose hr hm hs)

private lemma exists_fin_sum_singleton_eq_multiset {S : Multiset ℕ} (hS : S ≠ 0) :
    ∃ (m : ℕ) (_ : 0 < m) (s : Fin m → ℕ), S = ∑ i : Fin m, {s i} := by
  induction S using Multiset.induction_on with
  | empty => exact absurd rfl hS
  | @cons a S ih =>
    by_cases hS0 : S = 0
    · subst hS0
      refine ⟨1, Nat.one_pos, fun _ ↦ a, ?_⟩
      simp
    · obtain ⟨m, hm, s, hEq⟩ := ih hS0
      refine ⟨m + 1, Nat.succ_pos m, Fin.cons a s, ?_⟩
      rw [Fin.sum_univ_succ, hEq, Multiset.singleton_add]
      rfl

/-- **Decomposition theorem (, multiset convergence form)**: for `2 ≤ r`
and any nonempty multiset `S` with `∀ s ∈ S, r - 1 ≤ s`,
`(dualTuranSeq r S n : ℝ) / (n.choose r : ℝ)` converges to
`(S.map (fun s ↦ (dualTuranSeqDensity r {s}) ^ (-1 / (r - 1)))).sum ^ (-r + 1)`. -/
theorem tendsto_dualTuranSeq_div_choose_of_sub_one_le {r : ℕ} (hr : 2 ≤ r) {S : Multiset ℕ}
    (hSne : S ≠ 0) (hS : ∀ s ∈ S, r - 1 ≤ s) :
    Tendsto (fun n : ℕ ↦ (dualTuranSeq r S n : ℝ) / (n.choose r : ℝ)) atTop
      (nhds ((S.map (fun s ↦ (dualTuranSeqDensity r {s}) ^
        (-(1 : ℝ) / ((r : ℝ) - 1)))).sum ^ (-(r : ℝ) + 1))) := by
  obtain ⟨m, hm, s, rfl⟩ := exists_fin_sum_singleton_eq_multiset hSne
  have hs : ∀ i : Fin m, r - 1 ≤ s i := fun i ↦
    hS (s i) (Multiset.mem_sum.mpr ⟨i, mem_univ i, Multiset.mem_singleton_self _⟩)
  have hmap : ∀ (k : ℕ) (f : Fin k → ℕ),
      ((∑ i : Fin k, ({f i} : Multiset ℕ)).map (fun s ↦ (dualTuranSeqDensity r {s}) ^
        (-(1 : ℝ) / ((r : ℝ) - 1)))).sum =
        ∑ i : Fin k, (dualTuranSeqDensity r {f i}) ^ (-(1 : ℝ) / ((r : ℝ) - 1)) := by
    intro k f
    induction k with
    | zero => simp
    | succ k' ih =>
      simp only [Fin.sum_univ_succ, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
        Multiset.sum_singleton]
      rw [ih (fun i ↦ f i.succ)]
  rw [hmap m s]
  exact tendsto_dualTuranSeq_sum_singleton_div_choose hr hm hs

/-- **Decomposition theorem (, multiset density identity)**: for `2 ≤ r`
and any nonempty multiset `S` with `∀ s ∈ S, r - 1 ≤ s`, `dualTuranSeqDensity r S =
(S.map (fun s ↦ (dualTuranSeqDensity r {s}) ^ (-1 / (r - 1)))).sum ^ (-(r : ℝ) + 1)`. -/
theorem dualTuranSeqDensity_eq_sum_rpow {r : ℕ} (hr : 2 ≤ r) {S : Multiset ℕ} (hSne : S ≠ 0)
    (hS : ∀ s ∈ S, r - 1 ≤ s) :
    dualTuranSeqDensity r S =
      (S.map (fun s ↦ (dualTuranSeqDensity r {s}) ^ (-(1 : ℝ) / ((r : ℝ) - 1)))).sum ^
        (-(r : ℝ) + 1) :=
  dualTuranSeqDensity_eq_of_tendsto (tendsto_dualTuranSeq_div_choose_of_sub_one_le hr hSne hS)

end Decompose

end Papers.arxiv_2207_10052
