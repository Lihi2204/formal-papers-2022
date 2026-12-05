module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaxia Guan, Xian'an Jin, and Tianlong Ma,
   "A direct and elementary proof of the well-definedness of the interior and exterior polynomials
   of hypergraphs", arXiv:2201.12496 (v1), https://arxiv.org/abs/2201.12496. Original paper
   copyright (c) 2022 Xiaxia Guan, Xian'an Jin, and Tianlong Ma (retained under license), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or licensor is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.ExteriorPolynomial
public import Papers.arxiv_2201_12496.HypertreeRank

/-!
# Valence Transfer Characterization and Activity Comparison Across Hypertree Pairs

This module formalizes the valence-transfer and activity-comparison theory from Section 2 of
Xiaxia Guan, Xian'an Jin, and Tianlong Ma, *"A direct and elementary proof of the well-definedness
of the interior and exterior polynomials of hypergraphs"* (`arXiv:2201.12496v1`): transitivity of
valence transfer across distinct hyperedges, existence of incoming valence transfers into non-tight
nonempty hyperedge subsets, the tight-set characterization of pairwise valence transfer, transfer
monotonicity and non-transfer persistence between two hypertrees agreeing outside two hyperedges,
and invariance of internal and external activity for hyperedges above `max e₁ e₂`.

## Main declarations

- `Papers.arxiv_2201_12496.CanTransferValence.trans`: transitivity of valence transfer across
  distinct hyperedges `e₁, e₂, e₃` (`e₁ ≠ e₃`) in a connected hypergraph.
- `Papers.arxiv_2201_12496.exists_canTransferValence_of_not_isTightAt`,
  `Papers.arxiv_2201_12496.exists_mem_sdiff_canTransferValence_of_not_isTightAt`: every nonempty
  non-tight hyperedge subset `E' ⊆ H.edges` admits a valence transfer from `H.edges \ E'` into
  `E'`.
- `Papers.arxiv_2201_12496.canTransferValence_iff_ne_zero_and_forall_not_isTightAt`: `e` can
  transfer valence to `e'` (`e ≠ e'`) with respect to a hypertree `f` iff `f e ≠ 0` and no subset
  `E' ⊆ H.edges` containing `e'` and excluding `e` is tight at `f`.
- `Papers.arxiv_2201_12496.add_eq_and_lt_of_hypertree_pair`,
  `Papers.arxiv_2201_12496.canTransferValence_of_hypertree_pair_lt`,
  `Papers.arxiv_2201_12496.canTransferValence_left_of_lt`,
  `Papers.arxiv_2201_12496.canTransferValence_right_of_lt`,
  `Papers.arxiv_2201_12496.not_canTransferValence_source_of_lt`,
  `Papers.arxiv_2201_12496.not_canTransferValence_target_of_lt`,
  `Papers.arxiv_2201_12496.not_canTransferValence_pair_source_of_lt`,
  `Papers.arxiv_2201_12496.not_canTransferValence_pair_target_of_lt`: two-hypertree valence
  conservation, mutual transfer between `e₁` and `e₂`, single-edge transfer shifting, and joint
  non-transfer persistence between hypertrees `f₁, f₂` agreeing outside `{e₁, e₂}` with
  `f₁ e₁ < f₂ e₁`.
- `Papers.arxiv_2201_12496.IsInternallyActive.of_lt_left`,
  `Papers.arxiv_2201_12496.IsExternallyActive.of_lt_right`,
  `Papers.arxiv_2201_12496.isInternallyActive_iff_of_max_lt`,
  `Papers.arxiv_2201_12496.isExternallyActive_iff_of_max_lt`: directional preservation and full
  equivalence of internal and external activity above `max e₁ e₂`.

## Source correspondence

In `main.tex`:
- Section 2, Lemma 7 (lines 112–126): `Papers.arxiv_2201_12496.CanTransferValence.trans`.
- Section 2, Lemma 10 (lines 138–140):
  `Papers.arxiv_2201_12496.exists_canTransferValence_of_not_isTightAt`,
  `Papers.arxiv_2201_12496.exists_mem_sdiff_canTransferValence_of_not_isTightAt`.
- Section 2, Lemma 11 (lines 143–148):
  `Papers.arxiv_2201_12496.canTransferValence_iff_ne_zero_and_forall_not_isTightAt`.
- Section 2, standing setup and Lemma 12 (lines 149–162):
  `Papers.arxiv_2201_12496.add_eq_and_lt_of_hypertree_pair`,
  `Papers.arxiv_2201_12496.canTransferValence_of_hypertree_pair_lt`,
  `Papers.arxiv_2201_12496.canTransferValence_left_of_lt`,
  `Papers.arxiv_2201_12496.canTransferValence_right_of_lt`.
- Section 2, Lemma 13 (lines 163–176):
  `Papers.arxiv_2201_12496.not_canTransferValence_source_of_lt`,
  `Papers.arxiv_2201_12496.not_canTransferValence_target_of_lt`,
  `Papers.arxiv_2201_12496.not_canTransferValence_pair_source_of_lt`,
  `Papers.arxiv_2201_12496.not_canTransferValence_pair_target_of_lt`.
- Section 2, directional activity remarks and Lemma 14 (lines 177–180):
  `Papers.arxiv_2201_12496.IsInternallyActive.of_lt_left`,
  `Papers.arxiv_2201_12496.IsExternallyActive.of_lt_right`,
  `Papers.arxiv_2201_12496.isInternallyActive_iff_of_max_lt`,
  `Papers.arxiv_2201_12496.isExternallyActive_iff_of_max_lt`.
-/

@[expose] public section

open scoped Finset
open MultiHypergraph

namespace Papers.arxiv_2201_12496

/-! ### 1. Subset-sum transfer identity and transitivity of valence transfer -/

section Transitivity
variable {V E : Type*}

private lemma sum_elemTransfer_add_ite {g : E → ℕ} {a b : E} (hab : a ≠ b) (hga : 1 ≤ g a)
    (S : Finset E) :
    (∑ x ∈ S, elemTransfer g a b x) + @ite _ (a ∈ S) (Classical.dec _) 1 0 =
      (∑ x ∈ S, g x) + @ite _ (b ∈ S) (Classical.dec _) 1 0 := by
  classical
  rw [Subsingleton.elim (Classical.dec (a ∈ S)) inferInstance,
    Subsingleton.elim (Classical.dec (b ∈ S)) inferInstance]
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · simp [ha, hb, sum_elemTransfer ha hb hga]
    · have h1 := Finset.add_sum_erase S (elemTransfer g a b) ha
      have h2 := Finset.add_sum_erase S g ha
      have hrest : ∑ x ∈ S.erase a, elemTransfer g a b x = ∑ x ∈ S.erase a, g x :=
        Finset.sum_congr rfl fun x hx ↦ elemTransfer_apply_other
          (Finset.mem_erase.mp hx).1 (fun hxb ↦ hb (hxb ▸ (Finset.mem_erase.mp hx).2))
      rw [elemTransfer_apply_first hab, hrest] at h1
      simp only [ha, hb, ↓reduceIte]; omega
  · by_cases hb : b ∈ S
    · have h1 := Finset.add_sum_erase S (elemTransfer g a b) hb
      have h2 := Finset.add_sum_erase S g hb
      have hrest : ∑ x ∈ S.erase b, elemTransfer g a b x = ∑ x ∈ S.erase b, g x :=
        Finset.sum_congr rfl fun x hx ↦ elemTransfer_apply_other
          (fun hxa ↦ ha (hxa ▸ (Finset.mem_erase.mp hx).2)) (Finset.mem_erase.mp hx).1
      rw [elemTransfer_apply_second hab, hrest] at h1
      simp only [ha, hb, ↓reduceIte]; omega
    · have hall : ∑ x ∈ S, elemTransfer g a b x = ∑ x ∈ S, g x :=
        Finset.sum_congr rfl fun x hx ↦ elemTransfer_apply_other
          (fun hxa ↦ ha (hxa ▸ hx)) (fun hxb ↦ hb (hxb ▸ hx))
      simp [ha, hb, hall]

private lemma elemTransfer_eq_zero_of_notMem {H : MultiHypergraph V E} {f : E → ℕ}
    (hf : H.IsHypertree f) {a b d : E} (ha : a ∈ H.edges) (hb : b ∈ H.edges) (hd : d ∉ H.edges) :
    elemTransfer f a b d = 0 := by
  have hda : d ≠ a := fun h ↦ hd (h ▸ ha)
  have hdb : d ≠ b := fun h ↦ hd (h ▸ hb)
  rw [elemTransfer_apply_other hda hdb]
  exact hf.apply_eq_zero_of_notMem hd

/-- **Transitivity of valence transfer.** In a connected hypergraph `H` with nonempty hyperedges,
if `f` is a spanning hypertree of `H`, `e₁ ≠ e₃`, `f` can transfer valence from `e₁` to `e₂`, and
`f` can transfer valence from `e₂` to `e₃`, then `f` can transfer valence from `e₁` to `e₃`. -/
theorem CanTransferValence.trans {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    {f : E → ℕ} (hf : H.IsHypertree f) {e₁ e₂ e₃ : E} (he₁₃ : e₁ ≠ e₃)
    (h12 : H.CanTransferValence f e₁ e₂) (h23 : H.CanTransferValence f e₂ e₃) :
    H.CanTransferValence f e₁ e₃ := by
  have he₁ : e₁ ∈ H.edges := h12.mem_edges_left
  have he₃ : e₃ ∈ H.edges := h23.mem_edges_right
  have hfe₁ : 1 ≤ f e₁ := h12.one_le
  refine ⟨he₁, he₃, he₁₃, hfe₁, ?_⟩
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  refine isHypertree_of_forall_exists_hypertree_sum_le hconn hne
    (fun d hd ↦ elemTransfer_eq_zero_of_notMem hf he₁ he₃ hd)
    ((sum_elemTransfer he₁ he₃ hfe₁).trans (IsHypertree.sum_edges_eq_card_verts_sub_one hV hf))
    ?_
  intro E' _ _
  have hs1 := sum_elemTransfer_add_ite h12.ne hfe₁ E'
  have hs2 := sum_elemTransfer_add_ite h23.ne h23.one_le E'
  have hs3 := sum_elemTransfer_add_ite he₁₃ hfe₁ E'
  split_ifs at hs1 hs2 hs3 with h1E h2E h3E
  all_goals first
    | exact ⟨elemTransfer f e₂ e₃, h23.isHypertree_elemTransfer, by omega⟩
    | exact ⟨elemTransfer f e₁ e₂, h12.isHypertree_elemTransfer, by omega⟩

end Transitivity

/-! ### 2. Incoming valence transfers into non-tight hyperedge subsets -/

section NonTightTransfer
variable {V E : Type*}

private lemma canTransferValence_of_forall_isTightAt_mem {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    {f : E → ℕ} (hf : H.IsHypertree f) {e₁ e₂ : E}
    (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₁₂ : e₁ ≠ e₂) (hfe₁ : 1 ≤ f e₁)
    (htight : ∀ S ⊆ H.edges, e₂ ∈ S → IsTightAt H f S → e₁ ∈ S) :
    H.CanTransferValence f e₁ e₂ := by
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  refine ⟨he₁, he₂, he₁₂, hfe₁, isHypertree_of_sum_eq_and_le_leviExcess hconn hne
    (fun d hd ↦ elemTransfer_eq_zero_of_notMem hf he₁ he₂ hd)
    ((sum_elemTransfer he₁ he₂ hfe₁).trans (IsHypertree.sum_edges_eq_card_verts_sub_one hV hf))
    ?_⟩
  intro S hS _
  classical
  have hs := sum_elemTransfer_add_ite he₁₂ hfe₁ S
  rw [Subsingleton.elim (Classical.dec (e₁ ∈ S)) inferInstance,
    Subsingleton.elim (Classical.dec (e₂ ∈ S)) inferInstance] at hs
  have hle := IsHypertree.sum_le_leviExcess hne hf hS
  by_cases h1S : e₁ ∈ S <;> by_cases h2S : e₂ ∈ S <;> simp only [h1S, h2S, ↓reduceIte] at hs
  · omega
  · omega
  · have hnot_t : ∑ d ∈ S, f d ≠ leviExcess H S :=
      fun ht ↦ h1S (htight S hS h2S (isTightAt_iff.mpr ht))
    omega
  · omega

private lemma isTightAt_biUnion_of_nonempty [DecidableEq E] {H : MultiHypergraph V E}
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) {f : E → ℕ} (hf : H.IsHypertree f)
    {I : Finset E} (hI : I.Nonempty) (M : E → Finset E)
    (hM_sub : ∀ x ∈ I, M x ⊆ H.edges) (hM_tight : ∀ x ∈ I, IsTightAt H f (M x)) :
    I.biUnion M ⊆ H.edges ∧ IsTightAt H f (I.biUnion M) := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton x =>
    rw [Finset.singleton_biUnion]
    exact ⟨hM_sub x (Finset.mem_singleton_self x), hM_tight x (Finset.mem_singleton_self x)⟩
  | cons x S hxS hSne ih =>
    rw [Finset.cons_eq_insert, Finset.biUnion_insert]
    have hx_mem : x ∈ Finset.cons x S hxS := Finset.mem_cons_self x S
    have ih' := ih (fun y hy ↦ hM_sub y (Finset.mem_cons_of_mem hy))
      (fun y hy ↦ hM_tight y (Finset.mem_cons_of_mem hy))
    exact ⟨Finset.union_subset (hM_sub x hx_mem) ih'.1,
      (hM_tight x hx_mem).union hne hf (hM_sub x hx_mem) ih'.1 ih'.2⟩

/-- **Incoming valence transfer into a non-tight nonempty subset.** In a connected hypergraph `H`
with nonempty hyperedges, if `f` is a spanning hypertree of `H` and `E' ⊆ H.edges` is nonempty and
not tight at `f`, then there exist `e₁ ∈ H.edges` with `e₁ ∉ E'` and `e₂ ∈ E'` such that `f` can
transfer valence from `e₁` to `e₂`. -/
theorem exists_canTransferValence_of_not_isTightAt {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    {f : E → ℕ} (hf : H.IsHypertree f) {E' : Finset E}
    (hE'_sub : E' ⊆ H.edges) (hE'_ne : E'.Nonempty) (hnot_tight : ¬ IsTightAt H f E') :
    ∃ e₁ ∈ H.edges, e₁ ∉ E' ∧ ∃ e₂ ∈ E', H.CanTransferValence f e₁ e₂ := by
  classical
  have hEdges_tight : IsTightAt H f H.edges := IsHypertree.isTightAt_edges hconn hne hf
  let TF (x : E) : Finset (Finset E) :=
    H.edges.powerset.filter fun S ↦ x ∈ S ∧ IsTightAt H f S
  have hexM : ∀ x : E, x ∈ H.edges →
      ∃ M ⊆ H.edges, x ∈ M ∧ IsTightAt H f M ∧
        ∀ S ⊆ H.edges, x ∈ S → IsTightAt H f S → M ⊆ S := fun x hx ↦ by
    have hx_mem : H.edges ∈ TF x :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hx, hEdges_tight⟩
    obtain ⟨M, hM_tf, hM_min⟩ := Finset.exists_min_image (TF x) Finset.card ⟨H.edges, hx_mem⟩
    rcases Finset.mem_filter.mp hM_tf with ⟨hM_pow, hxM, hM_t⟩
    have hM_sub : M ⊆ H.edges := Finset.mem_powerset.mp hM_pow
    refine ⟨M, hM_sub, hxM, hM_t, fun S hS hxS htS ↦ ?_⟩
    have hi_tf : M ∩ S ∈ TF x := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.inter_subset_left.trans hM_sub),
       Finset.mem_inter.mpr ⟨hxM, hxS⟩, hM_t.inter hne hf hM_sub hS htS⟩
    have hMeq : M ∩ S = M := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (hM_min (M ∩ S) hi_tf)
    exact hMeq ▸ Finset.inter_subset_right
  let M (x : E) : Finset E := if hx : x ∈ H.edges then (hexM x hx).choose else ∅
  have hM_spec : ∀ x ∈ H.edges, M x ⊆ H.edges ∧ x ∈ M x ∧ IsTightAt H f (M x) ∧
      ∀ S ⊆ H.edges, x ∈ S → IsTightAt H f S → M x ⊆ S := fun x hx ↦ by
    dsimp only [M]; split_ifs; exact (hexM x hx).choose_spec
  let U : Finset E := E'.biUnion M
  have hE'_sub_U : E' ⊆ U := fun x hx ↦
    Finset.mem_biUnion.mpr ⟨x, hx, (hM_spec x (hE'_sub hx)).2.1⟩
  rcases isTightAt_biUnion_of_nonempty hne hf hE'_ne M
    (fun x hx ↦ (hM_spec x (hE'_sub hx)).1)
    (fun x hx ↦ (hM_spec x (hE'_sub hx)).2.2.1) with ⟨hU_sub, hU_tight⟩
  by_contra hno
  have hf_zero : ∀ e₁ ∈ U \ E', f e₁ = 0 := fun e₁ he₁_diff ↦ by
    rcases Finset.mem_sdiff.mp he₁_diff with ⟨he₁U, he₁_notE'⟩
    rcases Finset.mem_biUnion.mp he₁U with ⟨e₂, he₂E', he₁M⟩
    have he₁E : e₁ ∈ H.edges := hU_sub he₁U
    have he₂E : e₂ ∈ H.edges := hE'_sub he₂E'
    have he₁₂ : e₁ ≠ e₂ := fun h ↦ he₁_notE' (h ▸ he₂E')
    by_contra hfe₁_nz
    have hcv : H.CanTransferValence f e₁ e₂ :=
      canTransferValence_of_forall_isTightAt_mem hconn hne hf he₁E he₂E he₁₂ (by omega)
        fun S hS he₂S htS ↦ (hM_spec e₂ he₂E).2.2.2 S hS he₂S htS he₁M
    exact hno ⟨e₁, he₁E, he₁_notE', e₂, he₂E', hcv⟩
  have hsum_eq : ∑ e ∈ U, f e = ∑ e ∈ E', f e := by
    rw [← Finset.union_sdiff_of_subset hE'_sub_U,
      Finset.sum_union Finset.disjoint_sdiff, Finset.sum_eq_zero hf_zero, add_zero]
  have hU_eq : ∑ e ∈ U, f e = leviExcess H U := isTightAt_iff.mp hU_tight
  have hE'_le : ∑ e ∈ E', f e ≤ leviExcess H E' := IsHypertree.sum_le_leviExcess hne hf hE'_sub
  have hE'_ne_ex : ∑ e ∈ E', f e ≠ leviExcess H E' := fun h ↦ hnot_tight (isTightAt_iff.mpr h)
  have hmono : leviExcess H E' ≤ leviExcess H U := leviExcess_mono hne hE'_sub_U
  omega

/-- Set-difference form of `exists_canTransferValence_of_not_isTightAt` under `[DecidableEq E]`. -/
theorem exists_mem_sdiff_canTransferValence_of_not_isTightAt [DecidableEq E]
    {H : MultiHypergraph V E} (hconn : H.leviGraph.Connected)
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) {f : E → ℕ} (hf : H.IsHypertree f)
    {E' : Finset E} (hE'_sub : E' ⊆ H.edges) (hE'_ne : E'.Nonempty)
    (hnot_tight : ¬ IsTightAt H f E') :
    ∃ e₁ ∈ H.edges \ E', ∃ e₂ ∈ E', H.CanTransferValence f e₁ e₂ := by
  obtain ⟨e₁, he₁E, he₁_not, e₂, he₂, hcv⟩ :=
    exists_canTransferValence_of_not_isTightAt hconn hne hf hE'_sub hE'_ne hnot_tight
  exact ⟨e₁, Finset.mem_sdiff.mpr ⟨he₁E, he₁_not⟩, e₂, he₂, hcv⟩

end NonTightTransfer

/-! ### 3. Necessary and sufficient tight-subset criterion for valence transfer -/

section TransferCharacterization
variable {V E : Type*}

/-- **Tight-subset characterization of valence transfer.** In a connected hypergraph `H` with
nonempty hyperedges, for a spanning hypertree `f` and distinct active hyperedges `e, e' ∈ H.edges`,
`f` can transfer valence from `e` to `e'` if and only if `f e ≠ 0` and no subset `E' ⊆ H.edges`
containing `e'` and excluding `e` is tight at `f`. -/
theorem canTransferValence_iff_ne_zero_and_forall_not_isTightAt {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {f : E → ℕ} (hf : H.IsHypertree f) {e e' : E}
    (he : e ∈ H.edges) (he' : e' ∈ H.edges) (hne_ee' : e ≠ e') :
    H.CanTransferValence f e e' ↔
      f e ≠ 0 ∧ ∀ E' ⊆ H.edges, e' ∈ E' → e ∉ E' → ¬ IsTightAt H f E' := by
  rw [hf.canTransferValence_iff_isHypertree he he' hne_ee']
  constructor
  · intro htr
    have hcv : H.CanTransferValence f e e' :=
      (hf.canTransferValence_iff_isHypertree he he' hne_ee').mpr htr
    have hpos : 1 ≤ f e := hcv.one_le
    refine ⟨by omega, fun E' hE' he'E' heE' ht ↦ ?_⟩
    have hle := IsHypertree.sum_le_leviExcess hne htr hE'
    have hs := sum_elemTransfer_add_ite hne_ee' hpos E'
    have htight := isTightAt_iff.mp ht
    split_ifs at hs
    omega
  · rintro ⟨_, hnot_tight⟩
    classical
    let R : Finset E := H.edges.filter fun x ↦ x = e' ∨ H.CanTransferValence f x e'
    have hR_sub : R ⊆ H.edges := Finset.filter_subset _ _
    have he'R : e' ∈ R := Finset.mem_filter.mpr ⟨he', Or.inl rfl⟩
    by_contra hnot_tr
    have hnot_cv : ¬ H.CanTransferValence f e e' :=
      fun hcv ↦ hnot_tr ((hf.canTransferValence_iff_isHypertree he he' hne_ee').mp hcv)
    have he_notR : e ∉ R := fun heR ↦ by
      rcases (Finset.mem_filter.mp heR).2 with rfl | hcv
      · exact hne_ee' rfl
      · exact hnot_cv hcv
    obtain ⟨y, hyE, hy_notR, z, hzR, hyz⟩ :=
      exists_canTransferValence_of_not_isTightAt hconn hne hf hR_sub ⟨e', he'R⟩
        (hnot_tight R hR_sub he'R he_notR)
    have hy_ne_e' : y ≠ e' := fun h ↦ hy_notR (h ▸ he'R)
    have hye' : H.CanTransferValence f y e' := by
      rcases (Finset.mem_filter.mp hzR).2 with rfl | hze'
      · exact hyz
      · exact CanTransferValence.trans hconn hne hf hy_ne_e' hyz hze'
    exact hy_notR (Finset.mem_filter.mpr ⟨hyE, Or.inr hye'⟩)

end TransferCharacterization

/-! ### 4. Valence transfer comparison across two hypertrees agreeing off `{e₁, e₂}` -/

section TwoHypertreeComparison
variable {V E : Type*}

/-- **Two-hypertree valence balance.** If `H.verts` is nonempty and two spanning hypertrees
`f₁, f₂` of `H` agree on all hyperedges outside `{e₁, e₂}` (`e₁, e₂ ∈ H.edges`, `e₁ ≠ e₂`) with
`f₁ e₁ < f₂ e₁`, then `f₁ e₁ + f₁ e₂ = f₂ e₁ + f₂ e₂` and `f₂ e₂ < f₁ e₂`. -/
theorem add_eq_and_lt_of_hypertree_pair {H : MultiHypergraph V E} (hV : H.verts.Nonempty)
    {f₁ f₂ : E → ℕ} (hf₁ : H.IsHypertree f₁) (hf₂ : H.IsHypertree f₂)
    {e₁ e₂ : E} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₁₂ : e₁ ≠ e₂)
    (hlt : f₁ e₁ < f₂ e₁)
    (heq_other : ∀ d ∈ H.edges, d ≠ e₁ → d ≠ e₂ → f₁ d = f₂ d) :
    f₁ e₁ + f₁ e₂ = f₂ e₁ + f₂ e₂ ∧ f₂ e₂ < f₁ e₂ := by
  classical
  have hsum : ∑ d ∈ H.edges, f₁ d = ∑ d ∈ H.edges, f₂ d :=
    (IsHypertree.sum_edges_eq_card_verts_sub_one hV hf₁).trans
      (IsHypertree.sum_edges_eq_card_verts_sub_one hV hf₂).symm
  have he₂_er : e₂ ∈ H.edges.erase e₁ := Finset.mem_erase.mpr ⟨he₁₂.symm, he₂⟩
  have ha1 := Finset.add_sum_erase H.edges f₁ he₁
  have ha2 := Finset.add_sum_erase (H.edges.erase e₁) f₁ he₂_er
  have hb1 := Finset.add_sum_erase H.edges f₂ he₁
  have hb2 := Finset.add_sum_erase (H.edges.erase e₁) f₂ he₂_er
  have hrest : ∑ d ∈ (H.edges.erase e₁).erase e₂, f₁ d =
      ∑ d ∈ (H.edges.erase e₁).erase e₂, f₂ d :=
    Finset.sum_congr rfl fun d hd ↦ by
      rcases Finset.mem_erase.mp hd with ⟨hd2, hd'⟩
      rcases Finset.mem_erase.mp hd' with ⟨hd1, hdE⟩
      exact heq_other d hdE hd1 hd2
  omega

private lemma sum_pair_decomp [DecidableEq E] (g : E → ℕ) {e₁ e₂ : E} (he₁₂ : e₁ ≠ e₂)
    (S : Finset E) :
    ∑ d ∈ S, g d = (∑ d ∈ (S.erase e₁).erase e₂, g d) +
      (if e₁ ∈ S then g e₁ else 0) + (if e₂ ∈ S then g e₂ else 0) := by
  by_cases h1 : e₁ ∈ S
  · have ha := Finset.add_sum_erase S g h1
    by_cases h2 : e₂ ∈ S
    · have hb := Finset.add_sum_erase (S.erase e₁) g (Finset.mem_erase.mpr ⟨he₁₂.symm, h2⟩)
      simp only [h1, h2, ↓reduceIte]; omega
    · have her2 : (S.erase e₁).erase e₂ = S.erase e₁ :=
        Finset.erase_eq_of_notMem fun h ↦ h2 (Finset.mem_erase.mp h).2
      rw [her2]; simp only [h1, h2, ↓reduceIte]; omega
  · have her1 : S.erase e₁ = S := Finset.erase_eq_of_notMem h1
    rw [her1]
    by_cases h2 : e₂ ∈ S
    · have hb := Finset.add_sum_erase S g h2
      simp only [h1, h2, ↓reduceIte]; omega
    · rw [Finset.erase_eq_of_notMem h2]; simp [h1, h2]

private lemma sum_pair_balance [DecidableEq E] {H : MultiHypergraph V E} {f₁ f₂ : E → ℕ}
    {e₁ e₂ : E} (he₁₂ : e₁ ≠ e₂)
    (heq_other : ∀ d ∈ H.edges, d ≠ e₁ → d ≠ e₂ → f₁ d = f₂ d)
    {S : Finset E} (hS : S ⊆ H.edges) :
    (∑ d ∈ S, f₁ d) + (if e₁ ∈ S then f₂ e₁ else 0) + (if e₂ ∈ S then f₂ e₂ else 0) =
      (∑ d ∈ S, f₂ d) + (if e₁ ∈ S then f₁ e₁ else 0) + (if e₂ ∈ S then f₁ e₂ else 0) := by
  have h1 := sum_pair_decomp f₁ he₁₂ S
  have h2 := sum_pair_decomp f₂ he₁₂ S
  have hrest : ∑ d ∈ (S.erase e₁).erase e₂, f₁ d = ∑ d ∈ (S.erase e₁).erase e₂, f₂ d :=
    Finset.sum_congr rfl fun d hd ↦ by
      rcases Finset.mem_erase.mp hd with ⟨hd2, hd'⟩
      rcases Finset.mem_erase.mp hd' with ⟨hd1, hdS⟩
      exact heq_other d (hS hdS) hd1 hd2
  omega

/-- **Mutual valence transfer between `e₁` and `e₂`.** In a connected hypergraph `H` with nonempty
hyperedges, if `f₁` and `f₂` are spanning hypertrees agreeing outside `{e₁, e₂}` with
`f₁ e₁ < f₂ e₁`, then `f₁` can transfer valence from `e₂` to `e₁` and `f₂` can transfer valence
from `e₁` to `e₂`. -/
theorem canTransferValence_of_hypertree_pair_lt {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {f₁ f₂ : E → ℕ} (hf₁ : H.IsHypertree f₁) (hf₂ : H.IsHypertree f₂)
    {e₁ e₂ : E} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₁₂ : e₁ ≠ e₂)
    (hlt : f₁ e₁ < f₂ e₁)
    (heq_other : ∀ d ∈ H.edges, d ≠ e₁ → d ≠ e₂ → f₁ d = f₂ d) :
    H.CanTransferValence f₁ e₂ e₁ ∧ H.CanTransferValence f₂ e₁ e₂ := by
  have hstep : ∀ {g₁ g₂ : E → ℕ} {a b : E},
      H.IsHypertree g₁ → H.IsHypertree g₂ → a ∈ H.edges → b ∈ H.edges → a ≠ b →
      g₁ a < g₂ a → (∀ d ∈ H.edges, d ≠ a → d ≠ b → g₁ d = g₂ d) →
      H.CanTransferValence g₁ b a := by
    intro g₁ g₂ a b hg₁ hg₂ ha hb hab hlt' heq'
    classical
    have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
    rcases add_eq_and_lt_of_hypertree_pair hV hg₁ hg₂ ha hb hab hlt' heq' with ⟨hbal, hlt_b⟩
    have hpos_b : 1 ≤ g₁ b := by omega
    refine ⟨hb, ha, hab.symm, hpos_b, isHypertree_of_forall_exists_hypertree_sum_le hconn hne
      (fun d hd ↦ elemTransfer_eq_zero_of_notMem hg₁ hb ha hd)
      ((sum_elemTransfer hb ha hpos_b).trans
        (IsHypertree.sum_edges_eq_card_verts_sub_one hV hg₁)) ?_⟩
    intro S hS _
    have hs := sum_elemTransfer_add_ite hab.symm hpos_b S
    have hsb := sum_pair_balance hab heq' hS
    rw [Subsingleton.elim (Classical.dec (b ∈ S)) inferInstance,
      Subsingleton.elim (Classical.dec (a ∈ S)) inferInstance] at hs
    by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
    · exact ⟨g₁, hg₁, by simp only [haS, hbS, ↓reduceIte] at hs; omega⟩
    · exact ⟨g₂, hg₂, by simp only [haS, hbS, ↓reduceIte] at hs hsb; omega⟩
    · exact ⟨g₁, hg₁, by simp only [haS, hbS, ↓reduceIte] at hs; omega⟩
    · exact ⟨g₁, hg₁, by simp only [haS, hbS, ↓reduceIte] at hs; omega⟩
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  rcases add_eq_and_lt_of_hypertree_pair hV hf₁ hf₂ he₁ he₂ he₁₂ hlt heq_other with ⟨_, hlt₂⟩
  exact ⟨hstep hf₁ hf₂ he₁ he₂ he₁₂ hlt heq_other,
    hstep hf₂ hf₁ he₂ he₁ he₁₂.symm hlt₂ fun d hd h2 h1 ↦ (heq_other d hd h1 h2).symm⟩

/-- **Source valence-transfer shift.** If `f₁, f₂` are spanning hypertrees of a connected
hypergraph `H` agreeing outside `{e₁, e₂}` with `f₁ e₁ < f₂ e₁`, and `f₁` can transfer valence
from `e₂` to `e` (`e ≠ e₁`), then `f₂` can transfer valence from `e₁` to `e`. -/
theorem canTransferValence_left_of_lt {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {f₁ f₂ : E → ℕ} (hf₁ : H.IsHypertree f₁) (hf₂ : H.IsHypertree f₂)
    {e₁ e₂ : E} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₁₂ : e₁ ≠ e₂)
    (hlt : f₁ e₁ < f₂ e₁)
    (heq_other : ∀ d ∈ H.edges, d ≠ e₁ → d ≠ e₂ → f₁ d = f₂ d)
    {e : E} (hee₁ : e ≠ e₁) (hcv : H.CanTransferValence f₁ e₂ e) :
    H.CanTransferValence f₂ e₁ e := by
  classical
  have he : e ∈ H.edges := hcv.mem_edges_right
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  rcases add_eq_and_lt_of_hypertree_pair hV hf₁ hf₂ he₁ he₂ he₁₂ hlt heq_other with ⟨_, hlt₂⟩
  rcases (canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hf₁
    he₂ he hcv.ne).mp hcv with ⟨_, hnot₁⟩
  refine (canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hf₂
    he₁ he hee₁.symm).mpr ⟨by omega, fun E₁ hE₁ heE₁ he₁E₁ ht₂ ↦ ?_⟩
  have hbal := sum_pair_balance he₁₂ heq_other hE₁
  have hle₁ := IsHypertree.sum_le_leviExcess hne hf₁ hE₁
  have htight₂ := isTightAt_iff.mp ht₂
  by_cases he₂E₁ : e₂ ∈ E₁
  · simp only [he₁E₁, he₂E₁, ↓reduceIte] at hbal; omega
  · simp only [he₁E₁, he₂E₁, ↓reduceIte] at hbal
    exact hnot₁ E₁ hE₁ heE₁ he₂E₁ (isTightAt_iff.mpr (by omega))

/-- **Target valence-transfer shift.** If `f₁, f₂` are spanning hypertrees of a connected
hypergraph `H` agreeing outside `{e₁, e₂}` with `f₁ e₁ < f₂ e₁`, and `f₁` can transfer valence
from `e` (`e ≠ e₂`) to `e₁`, then `f₂` can transfer valence from `e` to `e₂`. -/
theorem canTransferValence_right_of_lt {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {f₁ f₂ : E → ℕ} (hf₁ : H.IsHypertree f₁) (hf₂ : H.IsHypertree f₂)
    {e₁ e₂ : E} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₁₂ : e₁ ≠ e₂)
    (hlt : f₁ e₁ < f₂ e₁)
    (heq_other : ∀ d ∈ H.edges, d ≠ e₁ → d ≠ e₂ → f₁ d = f₂ d)
    {e : E} (hee₂ : e ≠ e₂) (hcv : H.CanTransferValence f₁ e e₁) :
    H.CanTransferValence f₂ e e₂ := by
  classical
  have he : e ∈ H.edges := hcv.mem_edges_left
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  rcases add_eq_and_lt_of_hypertree_pair hV hf₁ hf₂ he₁ he₂ he₁₂ hlt heq_other with ⟨hsum_eq, hlt₂⟩
  rcases (canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hf₁
    he he₁ hcv.ne).mp hcv with ⟨hfe₁_nz, hnot₁⟩
  have hfe_eq : f₁ e = f₂ e := heq_other e he hcv.ne hee₂
  refine (canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hf₂
    he he₂ hee₂).mpr ⟨hfe_eq ▸ hfe₁_nz, fun E₂ hE₂ he₂E₂ heE₂ ht₂ ↦ ?_⟩
  have hbal := sum_pair_balance he₁₂ heq_other hE₂
  have hle₁ := IsHypertree.sum_le_leviExcess hne hf₁ hE₂
  have htight₂ := isTightAt_iff.mp ht₂
  by_cases he₁E₂ : e₁ ∈ E₂
  · simp only [he₁E₂, he₂E₂, ↓reduceIte] at hbal
    exact hnot₁ E₂ hE₂ he₁E₂ heE₂ (isTightAt_iff.mpr (by omega))
  · simp only [he₁E₂, he₂E₂, ↓reduceIte] at hbal; omega

/-- **Persistence of joint source non-transfer (`DecidableEq`-free form).** Under the standing
two-hypertree hypotheses (`f₁ e₁ < f₂ e₁`, `f₁ = f₂` off `{e₁, e₂}`), if neither `e` nor `e₂`
can transfer valence to `e'` in `f₁` (`e ∉ {e₁, e₂}`, `e' ≠ e₂`, `e ≠ e'`), then neither `e` nor
`e₂` can transfer valence to `e'` in `f₂`. -/
theorem not_canTransferValence_source_of_lt {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {f₁ f₂ : E → ℕ} (hf₁ : H.IsHypertree f₁) (hf₂ : H.IsHypertree f₂)
    {e₁ e₂ : E} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₁₂ : e₁ ≠ e₂)
    (hlt : f₁ e₁ < f₂ e₁)
    (heq_other : ∀ d ∈ H.edges, d ≠ e₁ → d ≠ e₂ → f₁ d = f₂ d)
    {e e' : E} (he : e ∈ H.edges) (he' : e' ∈ H.edges)
    (hee₁ : e ≠ e₁) (hee₂ : e ≠ e₂) (he'e₂ : e' ≠ e₂) (hee' : e ≠ e')
    (hnot : ¬ H.CanTransferValence f₁ e e' ∧ ¬ H.CanTransferValence f₁ e₂ e') :
    ¬ H.CanTransferValence f₂ e e' ∧ ¬ H.CanTransferValence f₂ e₂ e' := by
  classical
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  rcases add_eq_and_lt_of_hypertree_pair hV hf₁ hf₂ he₁ he₂ he₁₂ hlt heq_other with ⟨_, hlt₂⟩
  have htight_f₂_of_not_e₂ : ∀ {S : Finset E}, S ⊆ H.edges → e₂ ∉ S →
      IsTightAt H f₁ S → IsTightAt H f₂ S := fun {S} hS he₂S ht₁ ↦ by
    have hbal := sum_pair_balance he₁₂ heq_other hS
    have hle₂ := IsHypertree.sum_le_leviExcess hne hf₂ hS
    have ht₁' := isTightAt_iff.mp ht₁
    by_cases he₁S : e₁ ∈ S <;>
      (simp only [he₁S, he₂S, ↓reduceIte] at hbal; exact isTightAt_iff.mpr (by omega))
  have hex_E₂ : ∃ E₂ ⊆ H.edges, e' ∈ E₂ ∧ e₂ ∉ E₂ ∧ IsTightAt H f₁ E₂ := by
    have hiff := canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hf₁
      he₂ he' he'e₂.symm
    by_contra hall; push Not at hall
    exact hnot.2 (hiff.mpr ⟨by omega, hall⟩)
  obtain ⟨E₂, hE₂, he'E₂, he₂E₂, htE₂⟩ := hex_E₂
  have hnot₂_e₂ : ¬ H.CanTransferValence f₂ e₂ e' := fun hcv₂ ↦
    ((canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hf₂
      he₂ he' he'e₂.symm).mp hcv₂).2 E₂ hE₂ he'E₂ he₂E₂ (htight_f₂_of_not_e₂ hE₂ he₂E₂ htE₂)
  refine ⟨?_, hnot₂_e₂⟩
  have hfe_eq : f₁ e = f₂ e := heq_other e he hee₁ hee₂
  by_cases hfe0 : f₁ e = 0
  · intro hcv₂; have := hcv₂.one_le; omega
  · have hex_E₁ : ∃ E₁ ⊆ H.edges, e' ∈ E₁ ∧ e ∉ E₁ ∧ IsTightAt H f₁ E₁ := by
      have hiff := canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hf₁
        he he' hee'
      by_contra hall; push Not at hall
      exact hnot.1 (hiff.mpr ⟨hfe0, hall⟩)
    obtain ⟨E₁, hE₁, he'E₁, heE₁, htE₁⟩ := hex_E₁
    have ht_inter : IsTightAt H f₂ (E₁ ∩ E₂) :=
      htight_f₂_of_not_e₂ (Finset.inter_subset_left.trans hE₁)
        (fun h ↦ he₂E₂ (Finset.mem_inter.mp h).2) (htE₁.inter hne hf₁ hE₁ hE₂ htE₂)
    intro hcv₂
    exact ((canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hf₂
      he he' hee').mp hcv₂).2 (E₁ ∩ E₂) (Finset.inter_subset_left.trans hE₁)
        (Finset.mem_inter.mpr ⟨he'E₁, he'E₂⟩) (fun h ↦ heE₁ (Finset.mem_inter.mp h).1) ht_inter

/-- **Persistence of joint target non-transfer (`DecidableEq`-free form).** Under the standing
two-hypertree hypotheses (`f₁ e₁ < f₂ e₁`, `f₁ = f₂` off `{e₁, e₂}`), if `e` (`e ∉ {e₁, e₂}`) can
transfer valence to neither `e₁` nor `e'` (`e ≠ e'`) in `f₁`, then `e` can transfer valence to
neither `e₁` nor `e'` in `f₂`. -/
theorem not_canTransferValence_target_of_lt {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {f₁ f₂ : E → ℕ} (hf₁ : H.IsHypertree f₁) (hf₂ : H.IsHypertree f₂)
    {e₁ e₂ : E} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₁₂ : e₁ ≠ e₂)
    (hlt : f₁ e₁ < f₂ e₁)
    (heq_other : ∀ d ∈ H.edges, d ≠ e₁ → d ≠ e₂ → f₁ d = f₂ d)
    {e e' : E} (he : e ∈ H.edges) (he' : e' ∈ H.edges)
    (hee₁ : e ≠ e₁) (hee₂ : e ≠ e₂) (hee' : e ≠ e')
    (hnot : ¬ H.CanTransferValence f₁ e e₁ ∧ ¬ H.CanTransferValence f₁ e e') :
    ¬ H.CanTransferValence f₂ e e₁ ∧ ¬ H.CanTransferValence f₂ e e' := by
  classical
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  rcases add_eq_and_lt_of_hypertree_pair hV hf₁ hf₂ he₁ he₂ he₁₂ hlt heq_other with ⟨hsum_eq, _⟩
  have htight_f₂_of_mem_e₁ : ∀ {S : Finset E}, S ⊆ H.edges → e₁ ∈ S →
      IsTightAt H f₁ S → IsTightAt H f₂ S := fun {S} hS he₁S ht₁ ↦ by
    have hbal := sum_pair_balance he₁₂ heq_other hS
    have hle₂ := IsHypertree.sum_le_leviExcess hne hf₂ hS
    have ht₁' := isTightAt_iff.mp ht₁
    by_cases he₂S : e₂ ∈ S <;>
      (simp only [he₁S, he₂S, ↓reduceIte] at hbal; exact isTightAt_iff.mpr (by omega))
  have hfe_eq : f₁ e = f₂ e := heq_other e he hee₁ hee₂
  by_cases hfe0 : f₁ e = 0
  · exact ⟨fun hcv ↦ by have := hcv.one_le; omega, fun hcv ↦ by have := hcv.one_le; omega⟩
  · have hex_E₃ : ∃ E₃ ⊆ H.edges, e₁ ∈ E₃ ∧ e ∉ E₃ ∧ IsTightAt H f₁ E₃ := by
      have hiff := canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hf₁
        he he₁ hee₁
      by_contra hall; push Not at hall
      exact hnot.1 (hiff.mpr ⟨hfe0, hall⟩)
    have hex_E₁ : ∃ E₁ ⊆ H.edges, e' ∈ E₁ ∧ e ∉ E₁ ∧ IsTightAt H f₁ E₁ := by
      have hiff := canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hf₁
        he he' hee'
      by_contra hall; push Not at hall
      exact hnot.2 (hiff.mpr ⟨hfe0, hall⟩)
    obtain ⟨E₃, hE₃, he₁E₃, heE₃, htE₃⟩ := hex_E₃
    obtain ⟨E₁, hE₁, he'E₁, heE₁, htE₁⟩ := hex_E₁
    have hU_sub : E₁ ∪ E₃ ⊆ H.edges := Finset.union_subset hE₁ hE₃
    have ht_union : IsTightAt H f₂ (E₁ ∪ E₃) :=
      htight_f₂_of_mem_e₁ hU_sub (Finset.mem_union_right E₁ he₁E₃)
        (htE₁.union hne hf₁ hE₁ hE₃ htE₃)
    have he_notU : e ∉ E₁ ∪ E₃ := fun h ↦ (Finset.mem_union.mp h).elim heE₁ heE₃
    exact ⟨fun hcv₂ ↦ ((canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hf₂
        he he₁ hee₁).mp hcv₂).2 (E₁ ∪ E₃) hU_sub (Finset.mem_union_right E₁ he₁E₃) he_notU ht_union,
      fun hcv₂ ↦ ((canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hf₂
        he he' hee').mp hcv₂).2 (E₁ ∪ E₃) hU_sub (Finset.mem_union_left E₃ he'E₁) he_notU ht_union⟩

end TwoHypertreeComparison

section TwoHypertreeSdiff
variable {V E : Type*} [DecidableEq E]

/-- **Persistence of joint source non-transfer on `H.edges \ {e₁, e₂}`.** If
`e, e' ∈ H.edges \ {e₁, e₂}` are distinct and neither `e` nor `e₂` can transfer valence to `e'`
in `f₁`, then neither `e` nor `e₂` can transfer valence to `e'` in `f₂`. -/
theorem not_canTransferValence_pair_source_of_lt {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {f₁ f₂ : E → ℕ} (hf₁ : H.IsHypertree f₁) (hf₂ : H.IsHypertree f₂)
    {e₁ e₂ : E} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₁₂ : e₁ ≠ e₂)
    (hlt : f₁ e₁ < f₂ e₁)
    (heq_other : ∀ d ∈ H.edges, d ≠ e₁ → d ≠ e₂ → f₁ d = f₂ d)
    {e e' : E} (he : e ∈ H.edges \ {e₁, e₂}) (he' : e' ∈ H.edges \ {e₁, e₂}) (hee' : e ≠ e')
    (hnot : ¬ H.CanTransferValence f₁ e e' ∧ ¬ H.CanTransferValence f₁ e₂ e') :
    ¬ H.CanTransferValence f₂ e e' ∧ ¬ H.CanTransferValence f₂ e₂ e' := by
  rcases Finset.mem_sdiff.mp he with ⟨heE, he_not⟩
  rcases Finset.mem_sdiff.mp he' with ⟨he'E, he'_not⟩
  exact not_canTransferValence_source_of_lt hconn hne hf₁ hf₂ he₁ he₂ he₁₂ hlt heq_other heE he'E
    (fun h ↦ he_not (by simp [h])) (fun h ↦ he_not (by simp [h]))
    (fun h ↦ he'_not (by simp [h])) hee' hnot

/-- **Persistence of joint target non-transfer on `H.edges \ {e₁, e₂}`.** If
`e, e' ∈ H.edges \ {e₁, e₂}` are distinct and `e` can transfer valence to neither `e₁` nor `e'`
in `f₁`, then `e` can transfer valence to neither `e₁` nor `e'` in `f₂`. -/
theorem not_canTransferValence_pair_target_of_lt {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {f₁ f₂ : E → ℕ} (hf₁ : H.IsHypertree f₁) (hf₂ : H.IsHypertree f₂)
    {e₁ e₂ : E} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₁₂ : e₁ ≠ e₂)
    (hlt : f₁ e₁ < f₂ e₁)
    (heq_other : ∀ d ∈ H.edges, d ≠ e₁ → d ≠ e₂ → f₁ d = f₂ d)
    {e e' : E} (he : e ∈ H.edges \ {e₁, e₂}) (he' : e' ∈ H.edges \ {e₁, e₂}) (hee' : e ≠ e')
    (hnot : ¬ H.CanTransferValence f₁ e e₁ ∧ ¬ H.CanTransferValence f₁ e e') :
    ¬ H.CanTransferValence f₂ e e₁ ∧ ¬ H.CanTransferValence f₂ e e' := by
  rcases Finset.mem_sdiff.mp he with ⟨heE, he_not⟩
  rcases Finset.mem_sdiff.mp he' with ⟨he'E, -⟩
  exact not_canTransferValence_target_of_lt hconn hne hf₁ hf₂ he₁ he₂ he₁₂ hlt heq_other heE he'E
    (fun h ↦ he_not (by simp [h])) (fun h ↦ he_not (by simp [h])) hee' hnot

end TwoHypertreeSdiff

/-! ### 5. Activity preservation and equivalence above `max e₁ e₂` -/

section OrderedActivityInvariance
variable {V E : Type*} [LinearOrder E]

/-- If `f₁, f₂` are spanning hypertrees of a connected hypergraph `H` agreeing outside `{e₁, e₂}`
with `f₁ e₁ < f₂ e₁`, then every hyperedge `e > e₁` that is internally active in `f₁` is also
internally active in `f₂`. -/
theorem IsInternallyActive.of_lt_left {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {f₁ f₂ : E → ℕ} (hf₁ : H.IsHypertree f₁) (hf₂ : H.IsHypertree f₂)
    {e₁ e₂ : E} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₁₂ : e₁ ≠ e₂)
    (hlt : f₁ e₁ < f₂ e₁)
    (heq_other : ∀ d ∈ H.edges, d ≠ e₁ → d ≠ e₂ → f₁ d = f₂ d)
    {e : E} (he₁_lt : e₁ < e) (hia : H.IsInternallyActive f₁ e) :
    H.IsInternallyActive f₂ e := by
  rcases H.isInternallyActive_iff_forall_not_canTransferValence.mp hia with ⟨he, hno₁⟩
  have hno_e1 : ¬ H.CanTransferValence f₁ e e₁ := hno₁ e₁ he₁ he₁_lt
  have hee₂ : e ≠ e₂ := fun h ↦ by
    subst h
    exact hno_e1 (canTransferValence_of_hypertree_pair_lt hconn hne hf₁ hf₂ he₁ he₂ he₁₂
      hlt heq_other).1
  have hee₁ : e ≠ e₁ := ne_of_gt he₁_lt
  refine H.isInternallyActive_iff_forall_not_canTransferValence.mpr ⟨he, fun x hxE hx_lt ↦ ?_⟩
  by_cases hxe₁ : x = e₁
  · subst hxe₁
    intro hcv₂
    have he1_to_e2 := (canTransferValence_of_hypertree_pair_lt hconn hne hf₁ hf₂ he₁ he₂ he₁₂
      hlt heq_other).2
    have he_to_e2 : H.CanTransferValence f₂ e e₂ :=
      CanTransferValence.trans hconn hne hf₂ hee₂ hcv₂ he1_to_e2
    have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
    rcases add_eq_and_lt_of_hypertree_pair hV hf₁ hf₂ he₁ he₂ he₁₂ hlt heq_other with ⟨_, hlt₂⟩
    exact hno_e1 (canTransferValence_right_of_lt hconn hne hf₂ hf₁ he₂ he₁ he₁₂.symm hlt₂
      (fun d hd h2 h1 ↦ (heq_other d hd h1 h2).symm) hee₁ he_to_e2)
  · exact (not_canTransferValence_target_of_lt hconn hne hf₁ hf₂ he₁ he₂ he₁₂ hlt heq_other
      he hxE hee₁ hee₂ (ne_of_gt hx_lt) ⟨hno_e1, hno₁ x hxE hx_lt⟩).2

/-- If `f₁, f₂` are spanning hypertrees of a connected hypergraph `H` agreeing outside `{e₁, e₂}`
with `f₁ e₁ < f₂ e₁`, then every hyperedge `e > e₂` that is externally active in `f₁` is also
externally active in `f₂`. -/
theorem IsExternallyActive.of_lt_right {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {f₁ f₂ : E → ℕ} (hf₁ : H.IsHypertree f₁) (hf₂ : H.IsHypertree f₂)
    {e₁ e₂ : E} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₁₂ : e₁ ≠ e₂)
    (hlt : f₁ e₁ < f₂ e₁)
    (heq_other : ∀ d ∈ H.edges, d ≠ e₁ → d ≠ e₂ → f₁ d = f₂ d)
    {e : E} (he₂_lt : e₂ < e) (hea : H.IsExternallyActive f₁ e) :
    H.IsExternallyActive f₂ e := by
  rcases H.isExternallyActive_iff_forall_not_canTransferValence.mp hea with ⟨he, hno₁⟩
  have hno_e2 : ¬ H.CanTransferValence f₁ e₂ e := hno₁ e₂ he₂ he₂_lt
  have hee₁ : e ≠ e₁ := fun h ↦ by
    subst h
    exact hno_e2 (canTransferValence_of_hypertree_pair_lt hconn hne hf₁ hf₂ he₁ he₂ he₁₂
      hlt heq_other).1
  have hee₂ : e ≠ e₂ := ne_of_gt he₂_lt
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  rcases add_eq_and_lt_of_hypertree_pair hV hf₁ hf₂ he₁ he₂ he₁₂ hlt heq_other with ⟨_, hlt₂⟩
  have hno₂_e1 : ¬ H.CanTransferValence f₂ e₁ e := fun hcv₂ ↦
    hno_e2 (canTransferValence_left_of_lt hconn hne hf₂ hf₁ he₂ he₁ he₁₂.symm hlt₂
      (fun d hd h2 h1 ↦ (heq_other d hd h1 h2).symm) hee₂ hcv₂)
  refine H.isExternallyActive_iff_forall_not_canTransferValence.mpr ⟨he, fun x hxE hx_lt ↦ ?_⟩
  by_cases hxe₁ : x = e₁
  · exact hxe₁ ▸ hno₂_e1
  · by_cases hxe₂ : x = e₂
    · subst hxe₂
      intro hcv₂
      have he1_to_e2 := (canTransferValence_of_hypertree_pair_lt hconn hne hf₁ hf₂ he₁ he₂ he₁₂
        hlt heq_other).2
      exact hno₂_e1 (CanTransferValence.trans hconn hne hf₂ hee₁.symm he1_to_e2 hcv₂)
    · exact (not_canTransferValence_source_of_lt hconn hne hf₁ hf₂ he₁ he₂ he₁₂ hlt heq_other
        hxE he hxe₁ hxe₂ hee₂ (ne_of_lt hx_lt) ⟨hno₁ x hxE hx_lt, hno_e2⟩).1

/-- **Invariance of internal activity above `max e₁ e₂`.** For any two spanning hypertrees
`f₁, f₂` of a connected hypergraph `H` agreeing outside `{e₁, e₂}` with `f₁ e₁ < f₂ e₁`, a
hyperedge `e > max e₁ e₂` is internally active with respect to `f₁` if and only if it is internally
active with respect to `f₂`. -/
theorem isInternallyActive_iff_of_max_lt {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {f₁ f₂ : E → ℕ} (hf₁ : H.IsHypertree f₁) (hf₂ : H.IsHypertree f₂)
    {e₁ e₂ : E} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₁₂ : e₁ ≠ e₂)
    (hlt : f₁ e₁ < f₂ e₁)
    (heq_other : ∀ d ∈ H.edges, d ≠ e₁ → d ≠ e₂ → f₁ d = f₂ d)
    {e : E} (hmax : max e₁ e₂ < e) :
    H.IsInternallyActive f₁ e ↔ H.IsInternallyActive f₂ e := by
  rcases max_lt_iff.mp hmax with ⟨he₁_lt, he₂_lt⟩
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  rcases add_eq_and_lt_of_hypertree_pair hV hf₁ hf₂ he₁ he₂ he₁₂ hlt heq_other with ⟨_, hlt₂⟩
  exact ⟨IsInternallyActive.of_lt_left hconn hne hf₁ hf₂ he₁ he₂ he₁₂ hlt heq_other he₁_lt,
    IsInternallyActive.of_lt_left hconn hne hf₂ hf₁ he₂ he₁ he₁₂.symm hlt₂
      (fun d hd h2 h1 ↦ (heq_other d hd h1 h2).symm) he₂_lt⟩

/-- **Invariance of external activity above `max e₁ e₂`.** For any two spanning hypertrees
`f₁, f₂` of a connected hypergraph `H` agreeing outside `{e₁, e₂}` with `f₁ e₁ < f₂ e₁`, a
hyperedge `e > max e₁ e₂` is externally active with respect to `f₁` if and only if it is externally
active with respect to `f₂`. -/
theorem isExternallyActive_iff_of_max_lt {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {f₁ f₂ : E → ℕ} (hf₁ : H.IsHypertree f₁) (hf₂ : H.IsHypertree f₂)
    {e₁ e₂ : E} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₁₂ : e₁ ≠ e₂)
    (hlt : f₁ e₁ < f₂ e₁)
    (heq_other : ∀ d ∈ H.edges, d ≠ e₁ → d ≠ e₂ → f₁ d = f₂ d)
    {e : E} (hmax : max e₁ e₂ < e) :
    H.IsExternallyActive f₁ e ↔ H.IsExternallyActive f₂ e := by
  rcases max_lt_iff.mp hmax with ⟨he₁_lt, he₂_lt⟩
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  rcases add_eq_and_lt_of_hypertree_pair hV hf₁ hf₂ he₁ he₂ he₁₂ hlt heq_other with ⟨_, hlt₂⟩
  exact ⟨IsExternallyActive.of_lt_right hconn hne hf₁ hf₂ he₁ he₂ he₁₂ hlt heq_other he₂_lt,
    IsExternallyActive.of_lt_right hconn hne hf₂ hf₁ he₂ he₁ he₁₂.symm hlt₂
      (fun d hd h2 h1 ↦ (heq_other d hd h1 h2).symm) he₁_lt⟩

end OrderedActivityInvariance

end Papers.arxiv_2201_12496

