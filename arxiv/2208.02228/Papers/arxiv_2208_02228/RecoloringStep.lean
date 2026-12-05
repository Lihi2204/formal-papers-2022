module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Reem Mahmoud,
   "5‐Coloring reconfiguration of planar graphs with no short odd cycles", arXiv:2208.02228,
   https://arxiv.org/abs/2208.02228, DOI: https://doi.org/10.1002/jgt.23064. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.SimpleGraph.DegenerateMixing

/-!
# Inductive 5-Coloring Reconfiguration Steps (Low-Degree Lookahead and Pair Identification)

This module formalizes the inductive reconfiguration steps used in the proof of the Main Theorem of
Cranston and Mahmoud, *5-Coloring Reconfiguration of Planar Graphs with No Short Odd Cycles*
(`arXiv:2208.02228`): the degree-at-most-`2` lookahead step, pre-alignment of a reducible pair in
at most `2` recolorings per vertex, descent and lifting of colorings and recoloring sequences along
non-adjacent pair contraction `G.contractEdge s(v, w)`, and the combined `4 * Nat.card V` good-pair
inductive step.

## Main declarations

- `Papers.arxiv_2208_02228.exists_recoloringSeq_of_ncard_neighborSet_le_two`
- `Papers.arxiv_2208_02228.exists_recoloringSeq_align_pair`
- `Papers.arxiv_2208_02228.contractProjHom`, `Papers.arxiv_2208_02228.contractProjHom_def`,
  `Papers.arxiv_2208_02228.contractProjHom_apply`
- `Papers.arxiv_2208_02228.descendContractEdge`,
  `Papers.arxiv_2208_02228.descendContractEdge_def`,
  `Papers.arxiv_2208_02228.descendContractEdge_apply`,
  `Papers.arxiv_2208_02228.comap_contractProjHom_descendContractEdge`,
  `Papers.arxiv_2208_02228.comap_contractProjHom_eq`,
  `Papers.arxiv_2208_02228.descendContractEdge_comap_contractProjHom`,
  `Papers.arxiv_2208_02228.contractEdgeColoringEquiv`,
  `Papers.arxiv_2208_02228.contractEdgeColoringEquiv_apply`,
  `Papers.arxiv_2208_02228.contractEdgeColoringEquiv_symm_apply`
- `Papers.arxiv_2208_02228.lift_recoloringSeq_of_contractEdge`,
  `Papers.arxiv_2208_02228.natCard_quotient_edgeSetoid_add_one_of_ne`,
  `Papers.arxiv_2208_02228.exists_recoloringSeq_of_good_pair`

## Source correspondence

Corresponds to `main7.tex`:
- Proof of `\begin{mainthm}` (Case 1, lines 676–696):
  `exists_recoloringSeq_of_ncard_neighborSet_le_two`.
- Proof of `\begin{mainthm}` and  (Case 2 pre-alignment, lines 760–784):
  `exists_recoloringSeq_align_pair`.
- Proof of `\begin{mainthm}` and  (Case 2 pair identification and recoloring
  lift, lines 784–795): `contractProjHom`, `descendContractEdge`,
  `contractEdgeColoringEquiv`, `lift_recoloringSeq_of_contractEdge`,
  `natCard_quotient_edgeSetoid_add_one_of_ne`,
  `exists_recoloringSeq_of_good_pair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02228

open SimpleGraph
open scoped Finset

/-! ### Shared List Recoloring Helpers -/

section ListHelpers

variable {V α : Type*} [DecidableEq α]

private lemma vertexRecolorCount_append_tail {G : SimpleGraph V} :
    ∀ {L₁ L₂ : List (G.Coloring α)} {c : G.Coloring α},
      L₁.getLast? = some c → L₂.head? = some c → ∀ u : V,
        vertexRecolorCount (L₁ ++ L₂.tail) u =
          vertexRecolorCount L₁ u + vertexRecolorCount L₂ u
  | [], _, _, hlast, _, _ => by simp at hlast
  | [a], L₂, c, hlast, hhead, u => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    cases L₂ with
    | nil => simp at hhead
    | cons b L₂' =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases L₂' <;> simp
  | a :: b :: L₁', L₂, c, hlast, hhead, u => by
    have hlast' : (b :: L₁').getLast? = some c := by simpa using hlast
    have ih := vertexRecolorCount_append_tail hlast' hhead u
    rw [List.cons_append] at ih
    rw [List.cons_append, List.cons_append, vertexRecolorCount_cons_cons,
      vertexRecolorCount_cons_cons, ih]
    omega

private lemma vertexRecolorCount_pair_le_one {G : SimpleGraph V} (c₁ c₂ : G.Coloring α) (u : V) :
    vertexRecolorCount [c₁, c₂] u ≤ 1 := by
  rw [vertexRecolorCount_cons_cons, vertexRecolorCount_singleton]
  split_ifs <;> omega

private lemma vertexRecolorCount_pair_of_eq {G : SimpleGraph V} {c₁ c₂ : G.Coloring α} {u : V}
    (h : c₁ u = c₂ u) : vertexRecolorCount [c₁, c₂] u = 0 := by
  rw [vertexRecolorCount_cons_cons, vertexRecolorCount_singleton, add_zero]
  simp only [h, ↓reduceIte]

end ListHelpers

/-! ### Case 1: Low-Degree Lookahead Step -/

section LowDegreeStep

variable {V : Type*}

/-- If `v : V` has at most `2` neighbors in a finite graph `G` and the restrictions of proper
`5`-colorings `φA` and `φB` to `{u : V | u ≠ v}` are joined by a recoloring sequence `L'` in which
each vertex is recolored at most `4 * (Nat.card V - 1)` times, then `φA` and `φB` are joined in `G`
by a recoloring sequence `L` in which each vertex is recolored at most `4 * Nat.card V` times. -/
theorem exists_recoloringSeq_of_ncard_neighborSet_le_two [Finite V] {G : SimpleGraph V} {v : V}
    (hv : (G.neighborSet v).ncard ≤ 2) (φA φB : G.Coloring (Fin 5))
    {L' : List ((G.induce {u : V | u ≠ v}).Coloring (Fin 5))}
    (hL' : IsRecoloringSeqFrom (φA.induce {u : V | u ≠ v}) (φB.induce {u : V | u ≠ v}) L')
    (hcnt' : ∀ u : {u : V | u ≠ v}, vertexRecolorCount L' u ≤ 4 * (Nat.card V - 1)) :
    ∃ L : List (G.Coloring (Fin 5)),
      IsRecoloringSeqFrom φA φB L ∧ ∀ u : V, vertexRecolorCount L u ≤ 4 * Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hL'_comap : IsRecoloringSeqFrom (φA.comap (Embedding.induce {u : V | u ≠ v}).toHom)
      (φB.comap (Embedding.induce {u : V | u ≠ v}).toHom) L' := by
    rwa [← Coloring.induce_def, ← Coloring.induce_def]
  obtain ⟨L, hL, hcnt, hcv⟩ :=
    exists_isRecoloringSeqFrom_of_induce_ne v hv (by omega : 1 ≤ 2) (by omega : 2 + 2 + 1 ≤ 5)
      φA φB hL'_comap
  refine ⟨L, hL, fun u ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    let N : Finset {w : V | w ≠ u} := Finset.univ.filter fun w ↦ G.Adj u w.1
    have hN_img : Subtype.val '' (N : Set {w : V | w ≠ u}) = G.neighborSet u := by
      ext w
      refine ⟨?_, fun hadj ↦ ⟨⟨w, hadj.ne.symm⟩, ?_, rfl⟩⟩
      · rintro ⟨⟨z, hz⟩, hmem, rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hmem)).2
      · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
    have hN_card : #N = (G.neighborSet u).ncard := by
      rw [← hN_img, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    have hsum_eq :
        (∑ w : {w : V | w ≠ u}, if G.Adj u w.1 then vertexRecolorCount L' w else 0) =
          ∑ w ∈ N, vertexRecolorCount L' w := by
      rw [← Finset.sum_filter]
    have hsum_le : ∑ w ∈ N, vertexRecolorCount L' w ≤ 2 * (4 * (Nat.card V - 1)) := by
      calc ∑ w ∈ N, vertexRecolorCount L' w
          ≤ #N • (4 * (Nat.card V - 1)) := Finset.sum_le_card_nsmul N _ _ fun w _ ↦ hcnt' w
        _ = #N * (4 * (Nat.card V - 1)) := smul_eq_mul _ _
        _ ≤ 2 * (4 * (Nat.card V - 1)) := Nat.mul_le_mul_right _ (hN_card ▸ hv)
    have : Nonempty V := ⟨u⟩
    have hcard_pos : 1 ≤ Nat.card V := Nat.card_pos
    rw [hsum_eq] at hcv
    omega
  · rw [hcnt ⟨u, huv⟩]
    exact (hcnt' ⟨u, huv⟩).trans (by omega)

end LowDegreeStep

/-! ### Case 2A: Pre-Aligning a Reducible Pair -/

section AlignPair

variable {V : Type*}

private lemma exists_recoloringSeq_avoid_color_on_finset [Finite V]
    {G : SimpleGraph V} (φ : G.Coloring (Fin 5)) (β : Fin 5) (T : Finset V)
    (hT : ∀ u ∈ T, (G.neighborSet u).ncard ≤ 3 ∧ φ u = β) :
    ∃ (φ₁ : G.Coloring (Fin 5)) (L₁ : List (G.Coloring (Fin 5))),
      IsRecoloringSeqFrom φ φ₁ L₁ ∧
      (∀ z ∉ T, φ₁ z = φ z) ∧
      (∀ z ∈ T, φ₁ z ≠ β) ∧
      (∀ z ∉ T, vertexRecolorCount L₁ z = 0) ∧
      (∀ z ∈ T, vertexRecolorCount L₁ z ≤ 1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨φ, [φ], IsRecoloringSeqFrom.refl φ, fun _ _ ↦ rfl, fun _ hz ↦ (nomatch hz),
      fun _ _ ↦ rfl, fun _ hz ↦ (nomatch hz)⟩
  | @insert a T ha ih =>
    obtain ⟨φ₀, L₀, hseq₀, heq₀, hne₀, hcnt_out₀, hcnt_in₀⟩ :=
      ih fun u hu ↦ hT u (Finset.mem_insert_of_mem hu)
    obtain ⟨ha_deg, ha_col⟩ := hT a (Finset.mem_insert_self a T)
    have hφ₀_a : φ₀ a = β := (heq₀ a ha).trans ha_col
    let N_closed : Finset V := insert a (G.neighborSet a).toFinset
    have hN_card : #N_closed < 5 := by
      have hdeg_card : #(G.neighborSet a).toFinset = (G.neighborSet a).ncard := by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      calc #N_closed ≤ #(G.neighborSet a).toFinset + 1 := Finset.card_insert_le _ _
        _ = (G.neighborSet a).ncard + 1 := by rw [hdeg_card]
        _ ≤ 3 + 1 := Nat.add_le_add_right ha_deg 1
        _ < 5 := by omega
    obtain ⟨γ, hγ⟩ := exists_free_color_of_card_le (S := N_closed) φ₀ hN_card
    have hγ_ne_β : γ ≠ β := by
      have hne_a := hγ a (Finset.mem_insert_self _ _)
      rwa [hφ₀_a, ne_comm] at hne_a
    have hγ_adj : ∀ z : V, G.Adj a z → φ₀ z ≠ γ := fun z hadj ↦
      hγ z (Finset.mem_insert_of_mem (Set.mem_toFinset.mpr hadj))
    let φ₁ := φ₀.recolorVertex a γ hγ_adj
    have hstep : IsRecoloringSeqFrom φ₀ φ₁ [φ₀, φ₁] :=
      IsRecoloringSeqFrom.of_recolorVertex φ₀ a γ hγ_adj
    refine ⟨φ₁, L₀ ++ [φ₀, φ₁].tail, hseq₀.append hstep, ?_, ?_, ?_, ?_⟩
    · intro z hz
      have hza : z ≠ a := fun h ↦ hz (h ▸ Finset.mem_insert_self a T)
      have hzT : z ∉ T := fun h ↦ hz (Finset.mem_insert_of_mem h)
      exact (φ₀.recolorVertex_of_ne a γ hγ_adj hza).trans (heq₀ z hzT)
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzT
      · simpa [φ₁] using hγ_ne_β
      · have hza : z ≠ a := fun h ↦ ha (h ▸ hzT)
        rw [show φ₁ z = φ₀ z from φ₀.recolorVertex_of_ne a γ hγ_adj hza]
        exact hne₀ z hzT
    · intro z hz
      have hza : z ≠ a := fun h ↦ hz (h ▸ Finset.mem_insert_self a T)
      have hzT : z ∉ T := fun h ↦ hz (Finset.mem_insert_of_mem h)
      rw [vertexRecolorCount_append_tail hseq₀.2.2 hstep.2.1 z, hcnt_out₀ z hzT, zero_add,
        vertexRecolorCount_pair_of_eq (φ₀.recolorVertex_of_ne a γ hγ_adj hza).symm]
    · intro z hz
      rw [vertexRecolorCount_append_tail hseq₀.2.2 hstep.2.1 z]
      rcases Finset.mem_insert.mp hz with rfl | hzT
      · rw [hcnt_out₀ z ha, zero_add]
        exact vertexRecolorCount_pair_le_one φ₀ φ₁ z
      · have hza : z ≠ a := fun h ↦ ha (h ▸ hzT)
        rw [vertexRecolorCount_pair_of_eq (φ₀.recolorVertex_of_ne a γ hγ_adj hza).symm, add_zero]
        exact hcnt_in₀ z hzT

/-- Given distinct non-adjacent vertices `v` and `w` in a finite graph `G` such that
`G.neighborSet v ⊆ {v₁, v₂, v₃}`, `G.Adj v v₃`, `G.Adj w v₁`, `G.Adj w v₂`, and `v₃` has at most
`3` neighbors of degree at least `4`, any proper `5`-coloring `φ` can be transformed into a proper
`5`-coloring `φ'` with `φ' v = φ' w` via a recoloring sequence recoloring each vertex at most `2`
times. -/
theorem exists_recoloringSeq_align_pair [Finite V] {G : SimpleGraph V} {v v₁ v₂ v₃ w : V}
    (hv_nbr : G.neighborSet v ⊆ {v₁, v₂, v₃}) (hv₃ : G.Adj v v₃)
    (hw₁ : G.Adj w v₁) (hw₂ : G.Adj w v₂) (hvw : v ≠ w) (hnadj_vw : ¬ G.Adj v w)
    (hlvl : ({u ∈ G.neighborSet v₃ | 4 ≤ (G.neighborSet u).ncard}).ncard ≤ 3)
    (φ : G.Coloring (Fin 5)) :
    ∃ (φ' : G.Coloring (Fin 5)) (L : List (G.Coloring (Fin 5))),
      IsRecoloringSeqFrom φ φ' L ∧ φ' v = φ' w ∧ ∀ u : V, vertexRecolorCount L u ≤ 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let α : Fin 5 := φ w
  by_cases hφv : φ v = α
  · exact ⟨φ, [φ], IsRecoloringSeqFrom.refl φ, hφv, fun _ ↦ by simp⟩
  · by_cases hφv₃ : φ v₃ = α
    · let X : Set V := {u ∈ G.neighborSet v₃ | 4 ≤ (G.neighborSet u).ncard}
      let Y_fin : Finset V := insert w X.toFinset
      have hY_card : #Y_fin < 5 := by
        have hX_card : #X.toFinset = X.ncard := by
          rw [← Set.ncard_coe_finset, Set.coe_toFinset]
        calc #Y_fin ≤ #X.toFinset + 1 := Finset.card_insert_le _ _
          _ = X.ncard + 1 := by rw [hX_card]
          _ ≤ 3 + 1 := Nat.add_le_add_right hlvl 1
          _ < 5 := by omega
      obtain ⟨β, hβ⟩ := exists_free_color_of_card_le (S := Y_fin) φ hY_card
      have hβα : β ≠ α := (hβ w (Finset.mem_insert_self _ _)).symm
      have hβX : ∀ x ∈ X, φ x ≠ β := fun x hx ↦
        hβ x (Finset.mem_insert_of_mem (Set.mem_toFinset.mpr hx))
      let S : Finset V :=
        Finset.univ.filter fun u ↦ G.Adj v₃ u ∧ (G.neighborSet u).ncard ≤ 3 ∧ φ u = β
      obtain ⟨φ₁, L₁, hseq₁, heq₁, hne₁, hcnt_out₁, hcnt_in₁⟩ :=
        exists_recoloringSeq_avoid_color_on_finset φ β S fun u hu ↦ (Finset.mem_filter.mp hu).2.2
      have hv₃S : v₃ ∉ S := fun h ↦ hβα ((Finset.mem_filter.mp h).2.2.2.symm.trans hφv₃)
      have hwS : w ∉ S := fun h ↦ hβα (Finset.mem_filter.mp h).2.2.2.symm
      have hφ₁_w : φ₁ w = α := heq₁ w hwS
      have hv₃_free : ∀ z : V, G.Adj v₃ z → φ₁ z ≠ β := by
        intro z hadj
        by_cases hdeg : 4 ≤ (G.neighborSet z).ncard
        · have hzS : z ∉ S := fun h ↦ by
            have hle := (Finset.mem_filter.mp h).2.2.1
            omega
          rw [heq₁ z hzS]
          exact hβX z ⟨hadj, hdeg⟩
        · by_cases hcol : φ z = β
          · exact hne₁ z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hadj, by omega, hcol⟩)
          · have hzS : z ∉ S := fun h ↦ hcol (Finset.mem_filter.mp h).2.2.2
            rwa [heq₁ z hzS]
      let φ₂ := φ₁.recolorVertex v₃ β hv₃_free
      have hs₂ : IsRecoloringSeqFrom φ₁ φ₂ [φ₁, φ₂] :=
        IsRecoloringSeqFrom.of_recolorVertex φ₁ v₃ β hv₃_free
      have hw_ne_v₃ : w ≠ v₃ := fun h ↦ hnadj_vw (h ▸ hv₃)
      have hφ₂_w : φ₂ w = α := (φ₁.recolorVertex_of_ne v₃ β hv₃_free hw_ne_v₃).trans hφ₁_w
      have hv_free : ∀ z : V, G.Adj v z → φ₂ z ≠ α := by
        intro z hadj
        rcases hv_nbr hadj with rfl | rfl | rfl
        · exact hφ₂_w ▸ (φ₂.valid hw₁).symm
        · exact hφ₂_w ▸ (φ₂.valid hw₂).symm
        · simpa [φ₂] using hβα
      let φ₃ := φ₂.recolorVertex v α hv_free
      have hs₃ : IsRecoloringSeqFrom φ₂ φ₃ [φ₂, φ₃] :=
        IsRecoloringSeqFrom.of_recolorVertex φ₂ v α hv_free
      have hseq₁₂ := hseq₁.append hs₂
      refine ⟨φ₃, (L₁ ++ [φ₁, φ₂].tail) ++ [φ₂, φ₃].tail, hseq₁₂.append hs₃, ?_, ?_⟩
      · have hφ₃_v : φ₃ v = α := φ₂.recolorVertex_self v α hv_free
        have hφ₃_w : φ₃ w = α := (φ₂.recolorVertex_of_ne v α hv_free hvw.symm).trans hφ₂_w
        exact hφ₃_v.trans hφ₃_w.symm
      · intro u
        rw [vertexRecolorCount_append_tail hseq₁₂.2.2 hs₃.2.1 u,
          vertexRecolorCount_append_tail hseq₁.2.2 hs₂.2.1 u]
        by_cases huv₃ : u = v₃
        · subst huv₃
          have hs₂_le := vertexRecolorCount_pair_le_one φ₁ φ₂ u
          rw [hcnt_out₁ u hv₃S, zero_add,
            vertexRecolorCount_pair_of_eq (φ₂.recolorVertex_of_ne v α hv_free hv₃.ne.symm).symm,
            add_zero]
          omega
        · have hL₁_le : vertexRecolorCount L₁ u ≤ 1 := by
            by_cases huS : u ∈ S
            · exact hcnt_in₁ u huS
            · rw [hcnt_out₁ u huS]; omega
          have hs₃_le := vertexRecolorCount_pair_le_one φ₂ φ₃ u
          rw [vertexRecolorCount_pair_of_eq (φ₁.recolorVertex_of_ne v₃ β hv₃_free huv₃).symm,
            add_zero]
          omega
    · have hv_free : ∀ z : V, G.Adj v z → φ z ≠ α := by
        intro z hadj
        rcases hv_nbr hadj with rfl | rfl | rfl
        · exact (φ.valid hw₁).symm
        · exact (φ.valid hw₂).symm
        · exact hφv₃
      let φ' := φ.recolorVertex v α hv_free
      refine ⟨φ', [φ, φ'], IsRecoloringSeqFrom.of_recolorVertex φ v α hv_free, ?_, ?_⟩
      · exact (φ.recolorVertex_self v α hv_free).trans
          (φ.recolorVertex_of_ne v α hv_free hvw.symm).symm
      · intro u
        exact (vertexRecolorCount_pair_le_one φ φ' u).trans (by omega)

end AlignPair

/-! ### Case 2B: Pair Identification, Recoloring Lift, and Good-Pair Inductive Step -/

section ContractPairLift

variable {V α : Type*}

/-- When `v` and `w` are non-adjacent in `G`, the quotient projection `contractProj s(v, w)` is a
graph homomorphism `G →g G.contractEdge s(v, w)`. -/
def contractProjHom {G : SimpleGraph V} {v w : V} (hnadj : ¬ G.Adj v w) :
    G →g G.contractEdge s(v, w) where
  toFun := contractProj s(v, w)
  map_rel' {x y} hxy := by
    rw [contractEdge_adj_iff]
    refine ⟨fun heq ↦ ?_, x, y, hxy, rfl, rfl⟩
    rcases contractProj_eq_iff.mp heq with rfl | hpair
    · exact hxy.ne rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnadj hxy
      · exact hnadj hxy.symm

/-- Definitional expansion of `SimpleGraph.contractProjHom`. -/
theorem contractProjHom_def {G : SimpleGraph V} {v w : V} (hnadj : ¬ G.Adj v w) :
    (contractProjHom hnadj : V → Quotient (edgeSetoid s(v, w))) = contractProj s(v, w) := by rfl

/-- Evaluation of `SimpleGraph.contractProjHom` on a vertex `u`. -/
@[simp, grind =]
theorem contractProjHom_apply {G : SimpleGraph V} {v w : V} (hnadj : ¬ G.Adj v w) (u : V) :
    contractProjHom hnadj u = contractProj s(v, w) u := by rfl

/-- Descend a proper coloring `φ : G.Coloring α` satisfying `φ v = φ w` to a proper coloring of
`G.contractEdge s(v, w)`. -/
def descendContractEdge {G : SimpleGraph V} (φ : G.Coloring α) {v w : V}
    (hφ : φ v = φ w) : (G.contractEdge s(v, w)).Coloring α :=
  Coloring.mk
    (Quotient.lift φ fun x y hxy ↦ by
      rcases edgeSetoid_rel_iff.mp hxy with rfl | hpair
      · rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hφ
        · exact hφ.symm)
    fun {c₁ c₂} hadj ↦ by
      obtain ⟨_, x, y, hxy, rfl, rfl⟩ := contractEdge_adj_iff.mp hadj
      rw [contractProj_def]
      exact φ.valid hxy

/-- Definitional expansion of `descendContractEdge` on `Quotient.mk`. -/
theorem descendContractEdge_def {G : SimpleGraph V} (φ : G.Coloring α) {v w : V}
    (hφ : φ v = φ w) (u : V) :
    descendContractEdge φ hφ (Quotient.mk (edgeSetoid s(v, w)) u) = φ u := by rfl

/-- Evaluation of `descendContractEdge` on `contractProj s(v, w) u`. -/
@[simp, grind =]
theorem descendContractEdge_apply {G : SimpleGraph V} (φ : G.Coloring α) {v w : V}
    (hφ : φ v = φ w) (u : V) :
    descendContractEdge φ hφ (contractProj s(v, w) u) = φ u := by rfl

/-- Pulling `descendContractEdge φ hφ` back along `contractProjHom hnadj` recovers `φ`. -/
@[simp]
theorem comap_contractProjHom_descendContractEdge {G : SimpleGraph V} {v w : V}
    (hnadj : ¬ G.Adj v w) {φ : G.Coloring α} (hφ : φ v = φ w) :
    (descendContractEdge φ hφ).comap (contractProjHom hnadj) = φ := by
  ext u; simp

/-- Any coloring pulled back along `contractProjHom hnadj` assigns equal colors to `v` and `w`. -/
theorem comap_contractProjHom_eq {G : SimpleGraph V} {v w : V} (hnadj : ¬ G.Adj v w)
    (ψ : (G.contractEdge s(v, w)).Coloring α) :
    ψ.comap (contractProjHom hnadj) v = ψ.comap (contractProjHom hnadj) w :=
  congrArg ψ (contractProj_eq_iff.mpr (Or.inr rfl))

/-- Descending `ψ.comap (contractProjHom hnadj)` recovers `ψ`. -/
@[simp]
theorem descendContractEdge_comap_contractProjHom {G : SimpleGraph V} {v w : V}
    (hnadj : ¬ G.Adj v w) (ψ : (G.contractEdge s(v, w)).Coloring α)
    (h : ψ.comap (contractProjHom hnadj) v = ψ.comap (contractProjHom hnadj) w :=
      comap_contractProjHom_eq hnadj ψ) :
    descendContractEdge (ψ.comap (contractProjHom hnadj)) h = ψ := by
  ext q
  obtain ⟨u, rfl⟩ := Quotient.exists_rep q
  rw [← contractProj_def]
  simp

/-- Given non-adjacent vertices `v` and `w` in `G`, proper `α`-colorings of `G` assigning equal
colors to `v` and `w` correspond bijectively to proper `α`-colorings of `G.contractEdge s(v, w)`. -/
def contractEdgeColoringEquiv {G : SimpleGraph V} {v w : V} (hnadj : ¬ G.Adj v w) :
    {φ : G.Coloring α // φ v = φ w} ≃ (G.contractEdge s(v, w)).Coloring α where
  toFun φ := descendContractEdge φ.1 φ.2
  invFun ψ := ⟨ψ.comap (contractProjHom hnadj), comap_contractProjHom_eq hnadj ψ⟩
  left_inv φ := Subtype.ext (comap_contractProjHom_descendContractEdge hnadj φ.2)
  right_inv ψ := descendContractEdge_comap_contractProjHom hnadj ψ

/-- Forward evaluation of `contractEdgeColoringEquiv`. -/
@[simp]
theorem contractEdgeColoringEquiv_apply {G : SimpleGraph V} {v w : V} (hnadj : ¬ G.Adj v w)
    (φ : {φ : G.Coloring α // φ v = φ w}) :
    contractEdgeColoringEquiv hnadj φ = descendContractEdge φ.1 φ.2 := by rfl

/-- Inverse evaluation of `contractEdgeColoringEquiv`. -/
@[simp]
theorem contractEdgeColoringEquiv_symm_apply {G : SimpleGraph V} {v w : V} (hnadj : ¬ G.Adj v w)
    (ψ : (G.contractEdge s(v, w)).Coloring α) :
    ((contractEdgeColoringEquiv hnadj).symm ψ).1 = ψ.comap (contractProjHom hnadj) := by rfl

private noncomputable def splitContractColoring {G : SimpleGraph V} {v w : V}
    (hnadj : ¬ G.Adj v w) (φ₁ φ₂ : G.Coloring α)
    (h_away : ∀ u : V, u ≠ v → u ≠ w → φ₁ u = φ₂ u) : G.Coloring α := by
  classical
  refine Coloring.mk (fun u ↦ if u = v then φ₂ v else φ₁ u) fun {x y} hxy ↦ ?_
  by_cases hxv : x = v <;> by_cases hyv : y = v
  · exact (G.irrefl (hxv ▸ hyv ▸ hxy)).elim
  · subst hxv
    have hyw : y ≠ w := fun hyw ↦ hnadj (hyw ▸ hxy)
    simp only [↓reduceIte, hyv]
    rw [h_away y hyv hyw]
    exact φ₂.valid hxy
  · subst hyv
    have hxw : x ≠ w := fun hxw ↦ hnadj (hxw ▸ hxy).symm
    simp only [↓reduceIte, hxv]
    rw [h_away x hxv hxw]
    exact φ₂.valid hxy
  · simp only [hxv, hyv, ↓reduceIte]
    exact φ₁.valid hxy

private lemma splitContractColoring_self {G : SimpleGraph V} {v w : V} (hnadj : ¬ G.Adj v w)
    (φ₁ φ₂ : G.Coloring α) (h_away : ∀ u : V, u ≠ v → u ≠ w → φ₁ u = φ₂ u) :
    splitContractColoring hnadj φ₁ φ₂ h_away v = φ₂ v := by
  classical simp [splitContractColoring, Coloring.mk]

private lemma splitContractColoring_of_ne {G : SimpleGraph V} {v w : V} (hnadj : ¬ G.Adj v w)
    (φ₁ φ₂ : G.Coloring α) (h_away : ∀ u : V, u ≠ v → u ≠ w → φ₁ u = φ₂ u) {u : V} (hu : u ≠ v) :
    splitContractColoring hnadj φ₁ φ₂ h_away u = φ₁ u := by
  classical simp [splitContractColoring, Coloring.mk, hu]

private lemma lift_contractEdge_step [DecidableEq α] {G : SimpleGraph V} {v w : V}
    (hnadj : ¬ G.Adj v w) {ψ₁ ψ₂ : (G.contractEdge s(v, w)).Coloring α}
    (hstep : ∃ c₀, ∀ c, c ≠ c₀ → ψ₁ c = ψ₂ c) :
    ∃ L₀ : List (G.Coloring α),
      IsRecoloringSeqFrom (ψ₁.comap (contractProjHom hnadj))
        (ψ₂.comap (contractProjHom hnadj)) L₀ ∧
      ∀ u : V, vertexRecolorCount L₀ u =
        (if ψ₁ (contractProj s(v, w) u) = ψ₂ (contractProj s(v, w) u) then 0 else 1) := by
  let φ₁ := ψ₁.comap (contractProjHom hnadj)
  let φ₂ := ψ₂.comap (contractProjHom hnadj)
  obtain ⟨c₀, hc₀⟩ := hstep
  by_cases hc₀_eq : c₀ = contractProj s(v, w) v
  · have h_away : ∀ u : V, u ≠ v → u ≠ w → φ₁ u = φ₂ u := by
      intro u huv huw
      apply hc₀ (contractProj s(v, w) u)
      rw [hc₀_eq]
      intro heq
      rcases contractProj_eq_iff.mp heq with rfl | hpair
      · exact huv rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact huv rfl
        · exact huw rfl
    let θ := splitContractColoring hnadj φ₁ φ₂ h_away
    refine ⟨[φ₁, θ, φ₂], ⟨isRecoloringSeq_cons_cons.mpr ⟨⟨v, fun u hu ↦ ?_⟩,
      isRecoloringSeq_cons_cons.mpr ⟨⟨w, fun u huw ↦ ?_⟩, isRecoloringSeq_singleton G φ₂⟩⟩,
      rfl, rfl⟩, fun u ↦ ?_⟩
    · exact (splitContractColoring_of_ne hnadj φ₁ φ₂ h_away hu).symm
    · by_cases huv : u = v
      · subst huv; exact splitContractColoring_self hnadj φ₁ φ₂ h_away
      · exact (splitContractColoring_of_ne hnadj φ₁ φ₂ h_away huv).trans (h_away u huv huw)
    · rw [vertexRecolorCount_cons_cons, vertexRecolorCount_cons_cons,
        vertexRecolorCount_singleton, add_zero]
      by_cases huv : u = v
      · subst huv
        rw [show θ u = φ₂ u from splitContractColoring_self hnadj φ₁ φ₂ h_away]
        simp only [↓reduceIte, add_zero]
        rfl
      · rw [show θ u = φ₁ u from splitContractColoring_of_ne hnadj φ₁ φ₂ h_away huv]
        simp only [↓reduceIte, zero_add]
        rfl
  · obtain ⟨u₀, hu₀⟩ := Quotient.exists_rep c₀
    rw [← contractProj_def] at hu₀
    refine ⟨[φ₁, φ₂], ⟨isRecoloringSeq_cons_cons.mpr ⟨⟨u₀, fun u hu ↦ ?_⟩,
      isRecoloringSeq_singleton G φ₂⟩, rfl, rfl⟩, fun u ↦ ?_⟩
    · apply hc₀ (contractProj s(v, w) u)
      intro heq
      rcases contractProj_eq_iff.mp (heq.trans hu₀.symm) with rfl | hpair
      · exact hu rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hc₀_eq (hu₀.symm.trans (contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)))
        · exact hc₀_eq hu₀.symm
    · rw [vertexRecolorCount_cons_cons, vertexRecolorCount_singleton, add_zero]
      rfl

private lemma lift_contractEdge_seq_aux [DecidableEq α] {G : SimpleGraph V} {v w : V}
    (hnadj : ¬ G.Adj v w) :
    ∀ (L' : List ((G.contractEdge s(v, w)).Coloring α))
      {ψ₁ ψ₂ : (G.contractEdge s(v, w)).Coloring α},
      (G.contractEdge s(v, w)).IsRecoloringSeq α L' →
      L'.head? = some ψ₁ → L'.getLast? = some ψ₂ →
      ∃ L : List (G.Coloring α),
        IsRecoloringSeqFrom (ψ₁.comap (contractProjHom hnadj))
          (ψ₂.comap (contractProjHom hnadj)) L ∧
        ∀ u : V, vertexRecolorCount L u = vertexRecolorCount L' (contractProj s(v, w) u)
  | [], _, _, _, hhead, _ => by simp at hhead
  | [ψ], _, _, _, hhead, hlast => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
    subst hhead hlast
    exact ⟨[ψ.comap (contractProjHom hnadj)], IsRecoloringSeqFrom.refl _, fun _ ↦ rfl⟩
  | a :: b :: rest, _, ψ₂, hseq, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨hstep, htail⟩ := isRecoloringSeq_cons_cons.mp hseq
    have hlast' : (b :: rest).getLast? = some ψ₂ := by simpa using hlast
    obtain ⟨L₀, hL₀, hcnt₀⟩ := lift_contractEdge_step hnadj hstep
    obtain ⟨L_rest, hL_rest, hcnt_rest⟩ :=
      lift_contractEdge_seq_aux hnadj (b :: rest) htail rfl hlast'
    refine ⟨L₀ ++ L_rest.tail, hL₀.append hL_rest, fun u ↦ ?_⟩
    rw [vertexRecolorCount_append_tail hL₀.2.2 hL_rest.2.1 u, hcnt₀ u, hcnt_rest u,
      vertexRecolorCount_cons_cons]

/-- Lift a recoloring sequence `L'` on `G.contractEdge s(v, w)` between two descended colorings
`descendContractEdge φA' hA` and `descendContractEdge φB' hB` (`¬ G.Adj v w`) back to a recoloring
sequence `L` from `φA'` to `φB'` on `G` with per-vertex recolor counts bounded by those of `L'`. -/
theorem lift_recoloringSeq_of_contractEdge [DecidableEq α] {G : SimpleGraph V} {v w : V}
    (hnadj : ¬ G.Adj v w) {φA' φB' : G.Coloring α}
    (hA : φA' v = φA' w) (hB : φB' v = φB' w)
    {L' : List ((G.contractEdge s(v, w)).Coloring α)}
    (hL' : IsRecoloringSeqFrom (descendContractEdge φA' hA) (descendContractEdge φB' hB) L') :
    ∃ L : List (G.Coloring α),
      IsRecoloringSeqFrom φA' φB' L ∧
      ∀ u : V, vertexRecolorCount L u ≤ vertexRecolorCount L' (contractProj s(v, w) u) := by
  obtain ⟨L, hL, hcnt⟩ := lift_contractEdge_seq_aux hnadj L' hL'.1 hL'.2.1 hL'.2.2
  rw [comap_contractProjHom_descendContractEdge hnadj hA,
    comap_contractProjHom_descendContractEdge hnadj hB] at hL
  exact ⟨L, hL, fun u ↦ (hcnt u).le⟩

/-- Identifying any two distinct vertices `v ≠ w` on a finite vertex type decreases `Nat.card` by
`1`. -/
theorem natCard_quotient_edgeSetoid_add_one_of_ne [Finite V] {v w : V} (hvw : v ≠ w) :
    Nat.card (Quotient (edgeSetoid s(v, w))) + 1 = Nat.card V :=
  ((top_adj v w).mpr hvw).natCard_quotient_edgeSetoid_add_one

/-- Combined reducible-pair inductive step: if `v` and `w` are distinct non-adjacent vertices in a
finite graph `G` with `G.neighborSet v ⊆ {v₁, v₂, v₃}`, `G.Adj v v₃`, `G.Adj w v₁`, `G.Adj w v₂`,
and at most `3` neighbors of `v₃` of degree at least `4`, and if every pair of proper `5`-colorings
of `G.contractEdge s(v, w)` is joined by a recoloring sequence recoloring each vertex at most
`4 * (Nat.card V - 1)` times, then every pair of proper `5`-colorings of `G` is joined by a
recoloring sequence recoloring each vertex at most `4 * Nat.card V` times. -/
theorem exists_recoloringSeq_of_good_pair [Finite V] {G : SimpleGraph V} {v v₁ v₂ v₃ w : V}
    (hv_nbr : G.neighborSet v ⊆ {v₁, v₂, v₃}) (hv₃ : G.Adj v v₃)
    (hw₁ : G.Adj w v₁) (hw₂ : G.Adj w v₂) (hvw : v ≠ w) (hnadj_vw : ¬ G.Adj v w)
    (hlvl : ({u ∈ G.neighborSet v₃ | 4 ≤ (G.neighborSet u).ncard}).ncard ≤ 3)
    (hrec : ∀ ψA ψB : (G.contractEdge s(v, w)).Coloring (Fin 5),
      ∃ L', IsRecoloringSeqFrom ψA ψB L' ∧ ∀ q, vertexRecolorCount L' q ≤ 4 * (Nat.card V - 1))
    (φA φB : G.Coloring (Fin 5)) :
    ∃ L : List (G.Coloring (Fin 5)),
      IsRecoloringSeqFrom φA φB L ∧ ∀ u : V, vertexRecolorCount L u ≤ 4 * Nat.card V := by
  obtain ⟨φA', LA, hLA, hA_eq, hcntA⟩ :=
    exists_recoloringSeq_align_pair hv_nbr hv₃ hw₁ hw₂ hvw hnadj_vw hlvl φA
  obtain ⟨φB', LB, hLB, hB_eq, hcntB⟩ :=
    exists_recoloringSeq_align_pair hv_nbr hv₃ hw₁ hw₂ hvw hnadj_vw hlvl φB
  obtain ⟨L', hL', hcnt'⟩ :=
    hrec (descendContractEdge φA' hA_eq) (descendContractEdge φB' hB_eq)
  obtain ⟨Lmid, hLmid, hcnt_mid⟩ :=
    lift_recoloringSeq_of_contractEdge hnadj_vw hA_eq hB_eq hL'
  have hLB_rev := hLB.reverse
  have hLA_mid := hLA.append hLmid
  refine ⟨(LA ++ Lmid.tail) ++ LB.reverse.tail, hLA_mid.append hLB_rev, fun u ↦ ?_⟩
  rw [vertexRecolorCount_append_tail hLA_mid.2.2 hLB_rev.2.1 u,
    vertexRecolorCount_append_tail hLA.2.2 hLmid.2.1 u, vertexRecolorCount_reverse]
  have hmid_le : vertexRecolorCount Lmid u ≤ 4 * (Nat.card V - 1) :=
    (hcnt_mid u).trans (hcnt' (contractProj s(v, w) u))
  have hA_le := hcntA u
  have hB_le := hcntB u
  have : Nonempty V := ⟨v⟩
  have hcard_pos : 1 ≤ Nat.card V := Nat.card_pos
  omega

end ContractPairLift

end Papers.arxiv_2208_02228
